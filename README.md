# Code-analysis tools for large Lean 4 codebases

This repository applies the code-analysis techniques used on large legacy codebases to Lean 4 developments. The tools read any `lean4export` NDJSON export, the format Lean's own `leanexport` writes, so they work on any Lean 4 development: Mathlib itself, or any project built on it. The only project-specific input is which declarations count as the project's: a name prefix (`--project New.`), a list (`--library`), or `lcas classify` when there is no common prefix. The graph views also start from a root theorem, set with `--root`.

They are demonstrated on the Lean 4 proof of the Riemann Hypothesis by Levent Alpöge with Claude, in three versions:
- the human-readable edition ([lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`, 25 November 2026): 216,571 declarations including Mathlib, of which 20,131 are hand-written project theorems ([results](#what-it-finds-in-the-readable-edition));
- its community-maintained continuation, [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) `main` at `77e12824` (16 December 2026), whose history starts at `72fead1`: 254,226 declarations, of which 21,578 are hand-written project theorems ([results](#what-it-finds-on-the-community-main));
- the original export, as the machine wrote it (`40e56bab`, the head of that repository's `original` branch): 1,468,418 declarations, of which 680,197 are hand-written project theorems ([results](#what-it-finds-in-the-original-machine-written-proof)).

**Project** declarations are the proof's own, as opposed to Mathlib's and other libraries': names under `New.` in the readable edition and on `main`, and a list made by `lcas classify` for the original. **Hand-written** ones are those whose names the compiler didn't generate (`_simp_`, `_proof_`, equation lemmas, …; see [Caveats](#caveats)).

A proof of that size is too large to read front to back, so we ask the questions a refactoring tool would ask about a codebase:

1. **What is duplicated?**
   - Which statements are proved more than once under different names?
   - Which are special cases of others?
   - Which intermediate claims are proved inline again and again instead of becoming a lemma?
   - Which sets of assumptions are spelled out again and again instead of becoming a definition?
2. **How is the whole put together?** Where does the weight sit, what does each part need on its own, and where are the forks?

Two tools answer them:

| | |
|---|---|
| [`lcas`](lcas) | A command-line analyser (and library) for `lean4export` dumps: duplicate detection, concept candidates, and the dependency-graph analyses. |
| [`lcas-viz`](lcas-viz) | A desktop viewer for the dependency graph: split, dominator overview, flow (Sankey) and balance ranking. See [its README](lcas-viz/README.md) for screenshots. |

This README explains the methods first (how duplicates are found by content, how concept candidates are found, and the content graph the structural analyses run on), then the results for each version, then [usage](#usage).

## The problem with names

In a codebase you find copy-paste by comparing code. In Lean, the things worth comparing are *statements*. The same statement can look different in many ways, none of which change its meaning:

- different names for the theorem and its bound variables;
- implicit, explicit and instance binders;
- universe parameters named differently;
- hypotheses in a different order;
- a statement stated about a definition that is itself a copy of another definition.

A text diff sees all of these as different. The terms Lean's kernel (its final proof checker) receives have already lost some of the noise (notation, tactics, `variable` sections), so `lcas` works on the **kernel export**: [`lean4export`](https://github.com/leanprover/lean4export)'s NDJSON, which has every declaration as a fully elaborated term. It then hashes each declaration at increasing levels of abstraction.

## Finding duplicates by content

### L0: content hashes (names and proofs ignored)

Every expression gets a hash built from the hashes of its parts (BLAKE3, truncated to 128 bits):

- **Names of bound variables and binder kinds** (implicit, instance, …) are ignored.
- **Universe parameters** are hashed by their position in the declaration's parameter list, not their names.
- **A constant** is hashed by the content hash of *its declaration*, not its name. So two definitions with identical bodies under different names hash the same, and so does everything stated in terms of either. Names enter only where Lean itself depends on them: two inductive types with the same constructors are still different types, and axioms and opaque constants can't be unfolded.
- **A theorem's** content hash is its **statement** only. Two proofs of the same statement give the same theorem.

Hashes are computed in export order, which is a dependency order, so every constant's hash is known before it is used.

### L1: canonical statements (binder order, hypothesis order)

Two theorems can state the same thing with their arguments in a different order: `∀ a b, P a → Q b → R a b` versus `∀ b a, Q b → P a → R a b`. L1 hashes a statement so that the order of its leading binders doesn't matter:

1. **Number from the conclusion.** Split the type into its leading binders and its conclusion. Walk the conclusion in a fixed order and number each binder's variable at its first occurrence. Then walk the types of the numbered variables, numbering what they mention, until nothing new appears. These variables are fixed by the conclusion itself, so their numbering is canonical.
2. **Group what is left into components.** The remaining binders are hypotheses, and variables that occur only in hypotheses. Two of them are connected if one's type mentions the other, and connected sets form *components*. A component is one hypothesis with its private variables, e.g. `(n : ℕ) (hn : 0 < n)` where nothing else mentions `n`.
3. **Canonicalise each component on its own.** The binders in a component that no other binder mentions are ordered by hash, smallest first, and the component's variables are numbered in that order.
4. **Combine.** The statement hash combines:
   - the numbered conclusion;
   - the types of the numbered variables;
   - the **sorted multiset** of component hashes.

   The first two together are also kept separately as the statement's **key**.

Step 3 can tie when two binders have the same provisional hash. Ties are counted (137 theorems in the readable edition) and can only make two equal statements hash differently. They can never make two different statements hash alike, because the hash is still a hash of a correct encoding of the statement.

A **self-check** guards the implementation. Every N-th theorem is rebuilt with its leading binders in a random order that still respects dependencies, and the canonical hash must not change. On the readable edition there were 6,815 checks on genuinely permuted statements and 2,053 where no other order was possible or the random order happened to be the original, with 0 mismatches.

### Clauses

A conclusion `A ∧ B ∧ C` is split into **clauses**, each canonicalised with the same binders. Then a theorem that proves `A ∧ B` can be matched against one that proves only `B`.

### Subsumption: special cases

Two clauses with the same **key** (same conclusion and same conclusion-fixed variables) differ only in their components, i.e. their extra hypotheses. If one clause's components are a **sub-multiset** of the other's, the one with more hypotheses is a special case: it follows from the other by ignoring the extra hypotheses. `lcas report` buckets clauses by key and tests multiset inclusion within each bucket.

**Near pairs** are same-key clauses whose components differ in exactly one place, e.g. one hypothesis strengthened or weakened. They are candidates for a common generalisation, not proven relations.

### Fragments: claims inside proofs

Duplication in a proof isn't only between theorems. A claim proved inline with `have` or `let` in many proofs is a lemma that was never extracted.

With `scan --fragments`, `lcas` finds these inside proof terms. Each claim is canonicalised as a statement over its **local context**, the binders in scope at that point. Then:

- a fragment whose canonical statement equals or is subsumed by an **existing hand-written lemma** could have been proved by that lemma (unless its proof already just applies it);
- fragments with the same canonical statement in **several declarations** are repeated inline proofs.

### Bridges: proving the matches are real

A hash match is a claim, so `lcas bridges` turns each one into a **proof** a kernel can check. For every equal-statement or subsumption pair (B follows from A), it builds:

```text
B := fun (b₀ : B₀) … (bₙ : Bₙ) => @A b_{σ(0)} … b_{σ(m)}
```

Here σ maps A's binders to B's through their canonical roles. Extra hypotheses of B are simply not passed.

Each bridge is first checked **structurally**: after substituting σ, every binder type of A and A's conclusion must be syntactically identical to the corresponding ones of B. Then all bridges are appended to the export as new theorems and handed to an independent kernel, [con-ron](https://github.com/leanprover/con-ron). Alongside them, a **negative control** export contains a deliberately wrong bridge, which the kernel must reject. The results are in each version's section.

## Concept candidates: assumptions that travel together

A set of hypotheses that many theorems assume together may be an unnamed concept, which a `class` or `structure` could state once. The scan hashes every **hypothesis** (an instance or proposition argument) on its own, like an L1 component with its variables numbered locally, but ignoring universe levels and binder kind. So `[NumberField K]` hashes the same in every theorem, and `[Fact p]` the same as `(h : Fact p)`. `lcas concepts` then, for each hand-written project theorem:

- drops the hypotheses another hypothesis of the same theorem mentions. `[Field K]` has to be there for `[NumberField K]` to make sense, so it says nothing on its own;
- groups the rest by the variable they are about, so "`p` is prime and `p` is odd" differs from "`p` is prime and `q` is odd";
- reports the **closed frequent sets**: at least two hypotheses about one variable, together in at least `--min-theorems` theorems (default 15), that gain no other hypothesis in all of them.

Then it keeps what a maintainer would look at:

- a hypothesis that 100 or more library theorems also use is marked `[lib]`. Sets made only of those, such as `[Fintype ι] [DecidableEq ι]`, are library convention and are left out unless `--include-library` is given;
- sets that cover the same hypotheses of the same theorems through different variables are one row, and nested sets form a **family**;
- rows are ranked mainly by the number of **distinct source files** they occur in (times the hypotheses a name would replace). Elaboration copies a `variable` line's hypotheses into every theorem below it, so a set confined to one file is usually one line of source;
- a set that the fields of an existing structure contain is marked with that structure: the theorems spell out something already named;
- single hypotheses with a constant or literal argument, such as `5 ≤ p`, that many theorems in several files state are listed too: one assumption can be a concept as well.

## The content graph: structure without the copies

The structural analyses (`lcas dom`, `fanout`, `balance` and every view of [`lcas-viz`](lcas-viz)) run on a dependency graph whose nodes are **content**, not declarations: a theorem is its canonical statement (L1), anything else its content hash (L0). Declarations with the same content are one node, whatever they are called, so a lemma isn't counted as "needed" when an identical lemma elsewhere would do.

A node's dependencies are those of its first declaration in export order. For a definition every copy has the same body; for a theorem one proof is enough. Those dependencies were exported earlier, so the graph has no cycles, and nodes numbered in export order list dependencies first. Grouping by name instead had 478 cycles in the original export and 287 in the readable edition.

Names come back only for display. A node is shown under its hand-written library name if it has one (the established name of a fact the project restates), else its hand-written project name, else a generated one; its other names are listed as duplicates. A node is project code if its first declaration is.

On this graph:
- a node **dominates** another if every path from the root to the other passes through it, so the dominators of the root's dependencies form its **spine**;
- a node's **closure** is everything it depends on;
- a node is **balanced** when its project closure is much larger than its largest child's: it joins several large independent parts, a fork.

## What it finds in the readable edition

From `lcas report --project New.`:

| | count |
|---|---|
| theorems | 177,376 (20,131 hand-written project) |
| redundant theorems at L0 (same statement as another) | 23,935 |
| … at L1 (also up to binder order) | 24,614 (679 more) |
| hand-written project theorems sharing a statement with another one | 20 at L0, **26 at L1** |
| hand-written project theorems restating a library theorem | 2 |
| hand-written project clauses that are special cases of another | 35, all with a hand-written subsumer |
| near pairs between hand-written project clauses | 478 |
| `have`/`let` claims in hand-written project proofs | 38,167 |
| … provable directly by an existing hand-written lemma | 555 |
| claims proved inline in 2 or more hand-written project declarations | 1,007 (797 with no lemma of that statement; 45 of those in 5 or more) |

What this says:

- **The hand-written theorems are hardly duplicated.** Almost all of the 24,614 redundant theorems are compiler-generated restatements. The report separates hand-written from generated names, because only hand-written ones are refactoring targets.
- **The real duplication is inside proofs.** One of the claims proved inline with no lemma appears in 38 declarations. These are the extract-a-lemma refactorings.
- **Real examples.** `New.Floors.IntegralPlace.IsLargeLatticeData.box_eq` (`Spanning/Frames/BesselVector.lean`) and `…boxSet_eq` (`Spanning/Frames/StandardLevel.lean`) both prove `F.boxSet = unitaryLevel integers 1 T.splitGram`, with different proofs, in two files. Their L0 hashes differ, and only L1 matches them. Subsumption also finds intended patterns, e.g. `isBlockRule_iff_isMatch_of_le` is the `card n ≤ card n'` case from which `isBlockRule_iff_isMatch` is proved by symmetry. Not every match is a mistake.

**Validation.** con-ron accepted all 24,927 bridges and rejected the control with `application type mismatch` at `LcasBridge.bad_b4`, so every equal-statement and subsumption match above is a kernel-checked theorem.

## What it finds on the community `main`

[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) is cleaning up the readable edition; its `main` starts at `72fead1`. No export of it is published, so we made one ([how](#getting-an-export)). From `lcas report --project New.` on both:

| | `72fead1` (25 Nov) | `main` `77e12824` (16 Dec) |
|---|---:|---:|
| declarations (project and libraries) | 216,571 | 254,226 |
| hand-written project theorems | 20,131 | 21,578 |
| … sharing a statement with another one | 26 | **2** |
| … restating a library theorem | 2 | **13** |
| hand-written clauses that are special cases of another | 35 | 49 |
| near pairs between hand-written clauses | 478 | 534 |
| `have`/`let` claims in hand-written proofs | 38,167 | 32,061 |
| … provable directly by an existing hand-written lemma | 555 | **65** |
| … proved inline in 2+ declarations, with no lemma | 797 (45 in 5+) | 694 (25 in 5+) |

A few project namespaces under `src/Lib` lie outside `New.` (`Space`, `CMLattice`, `Grading`, …), so both columns count them as library.

What this says:

- **The cleanup removed nearly all duplicated theorems and most inline claims an existing lemma already proves.** The remaining pair is `New.Parameters.ne_zero_of_prime_coprime` and the private `New.OddPart.ne_zero_of_coprime` (`Lib/Cyclotomic/Kolyvagin/ReciprocityComponentBounds`).
- **Repeated inline claims changed least.** They are most of what is left to report.
- **New dependencies brought new overlaps.** `main` now uses [Tau Ceti](https://github.com/TauCetiProject/TauCeti) and a newer Mathlib, which state some of the project's own lemmas. 11 of the 13 restatements are such overlaps:
  - `New.LeFibreMeasure.congr`/`map`/`trans` and `TauCeti.IsLeFiberMeasure.congr`/`map`/`trans`;
  - `New.piPrimeValuation_of_ne`/`_pos`/`_self` and `TauCeti.ComplexMultiplication.piPrimeValuation_*`;
  - `New.conjTranspose_signMatrix`, `New.signMatrix_mul_self`, `New.Fock.signMatrix_eq_posProj_sub` and their `TauCeti.Fock` counterparts;
  - `New.exists_eq_smul_haar` and `MeasureTheory.Measure.exists_eq_smul_of_isMulRightInvariant`;
  - `New.measurePreserving_smul_prod` and `MeasureTheory.measurePreserving_smul_prod_withDensity`.

  The other two are intended: `New.grh` is `Main.lean`'s `LFunction_ne_zero_of_half_lt_re`, and `New.instIsPrecompleteOfFinite_lib` stands in for `IsPrecomplete.of_finite`.
- **The structure is the same.** The dominator spine runs `LFunction_ne_zero_of_half_lt_re` → `eventually_primeRemainder_…` → `primeRemainder_le` → `star_inequality` → `integral_forms_long` → … in both. On `main` one lemma is renamed (`…_le_rpow` to `…_le_mul_rpow`) and one step is inserted (`integral_forms_long_with_completion_cost`). The [viewer's README](lcas-viz/README.md) walks through `main`'s structure with screenshots.

**Validation.** con-ron accepted all 28,950 bridges (28,513 equal statements, 437 subsumptions) and rejected the control with `application type mismatch` at `LcasBridge.bad_b0`.

### Concept candidates on `main`

18,054 hand-written project theorems have hypotheses. They give 154 sets in at least 15 theorems, in 82 families. The authors already name their main structures with classes (`CMType` extends `NumberField` and `IsCMField`; `SemilocalField` extends `CommRing`, `TopologicalSpace` and `MeasureSpace`), so those don't show up. What remains:

- **one assumption, everywhere:** `HasEnoughRootsOfUnity E 5040` is stated in 296 theorems across 58 files, each time by hand. It comes with `S.IsAdmissible` in 116 of them (18 files) and with `CMType E` in 32 (15 files);
- **already named, but spelled out:** 7 sets lie inside an existing structure's fields. For example, 16 theorems assume `k.IsUnramified` and `5 ≤ p` separately, the two fields of `New.Lift.KummerChart.Letter.IsLongGap`;
- **project pairs across files:** `WeilData E` with `IsConjDisjoint`, `HasWeight` or `IsAdmissible` (8–11 files each), and `Place A` with `IsHermitianUnit` (89 theorems, 10 files);
- **`variable` blocks, ranked low:** `IsVacuum` with three topology and measure classes is in 58 theorems but only 3 files, and the locally compact group with a Haar measure in 1–3.

## What it finds in the original machine-written proof

The original's declarations share no project prefix, so `lcas classify` separates project from library code. It takes the readable edition's library names as known, then uses private names' modules, project namespaces and, last, dependencies. That gives 213,407 library declarations; the rest are project.

| | readable edition | original |
|---|---:|---:|
| content nodes | 189,547 | 1,134,842 |
| … edges | 9,099,293 | 99,130,705 |
| project content nodes | 39,015 | 945,254 |
| … with a hand-written name | 25,727 | 726,012 |
| hand-written project theorems restating another (L1) | 26 (0.1%) | **190,180 (28%)** |
| … restating a library theorem | 2 | 166 |
| most copies of one statement | 2 | 242 |
| hand-written clauses that are special cases of another | 35 | 14,062 |
| near pairs between hand-written clauses | 478 | 85,904 |
| inline claims provable by an existing lemma | 555 | 66,534 |
| claims proved inline in several hand-written declarations, with no lemma | 797 | 144,257 (14,158 in 5 or more) |
| project content nodes the root needs | 99.97% | 98.4% |
| axioms | `propext`, `Quot.sound`, `Classical.choice` | the same three |

What this says:

- **Nothing is assumed.** Both exports use only Lean's three standard axioms, so no `sorry` either. Namespaces such as `UpperTheory.LiteratureTheorems` hold proved theorems, not postulates.
- **The original's project is 28 times larger in hand-written content nodes, and much of it is restatement.** Inside proofs, 144,257 claims are proved inline in several places without ever becoming a lemma.
- **The same small facts are restated across the codebase.** A composition law, `GlobalTheory.spMap_comp_spMap`, is stated 242 times in 228 namespaces (`GlobalTheory.HomDescent.spMap_comp`, `Formalism.L2.PjFree.spMap_comp'`, …), and `conj_conj` 105 times in 103 namespaces. 1,740 of the 2,939 hand-written names containing `_alt` share their statement or content with another declaration. These are extract-a-lemma refactorings at a scale no reviewer could find by reading.
- **The repetition is not dead code.** After copies are merged, the root still needs 98.4% of the project's content. The proof re-derives what it needs where it needs it. It doesn't carry abandoned attempts.
- **The readable edition is far less repetitive, mostly at the level of whole theorems.** Scaled to each edition's size, a hand-written theorem in the original restates another about 200 times as often, and is a special case of another about 12 times as often.

**Validation.** Its bridges are not kernel-checked: con-ron would need about 50 GB of memory. Equal statements here rest on the canonicalisation, which the other two versions' checked bridges validate; the scan's self-check also re-hashed 4,903 random binder permutations with no mismatch.

### Its shape

The dominator spine (`lcas dom --library`). Each step dominates the next, and counts are content nodes reachable from the root only through that step:

| dominates | node |
|---:|---|
| 1,119,515 | `riemannHypothesis` (3 names) |
| 1,070,868 | `LFunction_ne_zero_of_half_lt_re` (also `UpperTheory.FinalTheorems.everyCharacter`, `allChi`) |
| 717,242 | `UpperTheory.FinalTheorems.everyCharacter_of_row` |
| 620,463 | `UpperTheory.LiteratureTheorems.every_character_of_literature_of_vWin` |
| 389,850 | `UpperTheory.Lit.every_character_of_theta_integrals_local_matching` |
| 318,708 | `UpperTheory.Lit.nonempty_hyps_definite_side_of_closed_bound` |
| 110,729 | `GlobalTheory.Fc.S0.StageU.hypotheses_nonempty_of_unramified_exponents_alt` |

The most balanced nodes (`lcas balance`, exact over all 726,012 hand-written project nodes) are:
- `GlobalTheory.Fc.S0.StageU.hypotheses_nonempty_of_unramified_exponents_alt`: closure 504,533, largest child 268,275;
- `UpperTheory.LiteratureTheorems.every_character_of_literature_of_vWin`: closure 778,189, largest child 567,894.

## Usage

Prebuilt binaries of `lcas` and `lcas-viz` for Linux (x86_64), macOS (arm64) and Windows (x86_64) are attached to each [release](https://github.com/ruoso/lean-proof-anatomy/releases). The viewer runs everywhere. Running `lcas scan` on Windows isn't recommended: its scratch columns rely on sparse files, which NTFS doesn't create by default, so the scan would allocate tens of gigabytes on disk.

To build from source instead, build each crate, always with a bounded `-j`:

```sh
(cd lcas && cargo build --release -j 8)
(cd lcas-viz && cargo build --release -j 8)
```

### Getting an export

The tools need a `lean4export` NDJSON (format 3) export. For the versions above:

- **readable edition:** [readable-solution.ndjson.zst](https://math.mit.edu/~drew/shortgrh/readable-solution.ndjson.zst);
- **original:** [solution.ndjson.zst](https://math.mit.edu/~drew/grh/solution.ndjson.zst) (7.7 GB);
- **any other development**, such as the community `main`: from Lean v4.35 on, the toolchain's own `leanexport` writes the format. In a project whose build cache has every module prebuilt (`lake exe cache get`, 15 GB here), name the theorems to export and it writes them with everything they depend on:

  ```sh
  lake exe cache get
  lake env leanexport Main -- riemannHypothesis riemannZeta_eq_zero_re LFunction_ne_zero_of_half_lt_re \
    LFunction_eq_zero_re LFunction_eq_zero_re_of_isPrimitive | zstd -T8 -o main.ndjson.zst
  ```

### Commands

```sh
# hashes, canonical statements, clauses, hypotheses, fragments and the dependency graph
# (--jobs N sets the worker threads; default: cores minus 2, at most 16)
zstd -dc export.ndjson.zst | lcas scan WORKDIR OUTDIR --fragments

# duplicate groups, subsumption, near pairs, fragment matches
lcas report OUTDIR --project New.          # or --library NAMES_FILE

# no common name prefix (the original): classify against a reference edition
lcas classify OUTDIR --reference REF_OUTDIR --reference-project New. --out library.txt
lcas report OUTDIR --library library.txt   # the other commands take --library too

# concept candidates; file counts (used for ranking) and file:line come from
# the .ilean files of a `lake build` of the exported commit
lcas locate OUTDIR .lake/build/lib/lean
lcas concepts OUTDIR --project New.        # or --library; --min-theorems N, --library-common N, --include-library

# bridges as NDJSON, ready to append to the export and check with a kernel
zstd -dc export.ndjson.zst | lcas bridges WORKDIR OUTDIR

# structure of the dependency graph
lcas dom OUTDIR --project New. --root riemannHypothesis
lcas fanout OUTDIR --project New.
lcas balance OUTDIR --project New.
```

`WORKDIR` holds large memory-mapped scratch columns and must be on a real disk, not tmpfs. The scan maps its columns from files, so it doesn't need the whole expression graph in RAM. Re-scan any `OUTDIR` made by an older `lcas`: `concepts` needs `hyps.tsv` and `structs.tsv`, which the scan writes with or without `--fragments`.

| output | contents |
|---|---|
| `decls.tsv`, `clauses.tsv` | Per declaration: kind, L0 content hash, L1 statement hash, key, binder roles, component count, ties. Per clause: key and components. |
| `frags.tsv` | Per `have`/`let` claim: its declaration, local context size, key, components and the head of its proof. |
| `hyps.tsv`, `structs.tsv` | Per hypothesis of every theorem: binder position, binder info, hash, the binders it mentions and their names, a constant-or-literal flag, a structure-field/instance flag, a rough rendering. Per structure: its fields, hashed the same way. |
| `edges.bin` | The dependency graph: one `u32` pair per edge between declaration indices. |
| `scan_stats.txt` | Counts, ties, self-check results and run time of the scan. |
| `l0_groups.tsv`, `l1_groups.tsv` | Groups of theorems with the same statement, tagged hand-written/generated and project/library; `l1_groups.tsv` has only the groups L1 adds, those spanning more than one L0 group. |
| `subsumed.tsv`, `near.tsv` | Special cases with their subsumers; one-component-apart pairs. |
| `frag_lemma.tsv`, `frag_repeated.tsv` | Inline claims an existing lemma proves; claims proved inline in several declarations. |
| `pairs.tsv`, `bridges.tsv`, `bridges.ndjson`, `bridges_bad.ndjson` | Candidate pairs, bridge status, the bridge declarations, and the negative control. |
| `locations.tsv` | From `lcas locate`: each declaration's source file, line and last line. |
| `concepts.tsv` | Concept candidates: fingerprint, family, files, `top_file` (share of its theorems in its busiest file), theorems, size, `implied` (how often its rarest hypothesis comes with all the others), hypotheses common in the library, merged variants, the variable, the hypotheses (with the binder names of the first use), `named_by`, sample theorems. |
| `concept_uses.tsv` | Every use of a candidate: fingerprint, theorem, `file:line`, the variable's binder position, and the binder positions of its hypotheses in the order of `concepts.tsv` (leading binders, from 0). |
| `recurring.tsv` | Recurring single assumptions: hash, files, theorems, the hypothesis, sample locations. |
| `report.txt`, `dom.tsv`, `balance.tsv`, `fanout.json` | Summaries. |
| `closure.bin`, `closure.idx/` | Exact closure size (all and project) of every content node, and every closure as a stack of bitmaps, from `lcas balance`; the viewer loads both. |

The viewer reads `OUTDIR` directly; see [lcas-viz/README.md](lcas-viz/README.md).

### Run times

As measured on one workstation; blank cells weren't measured:

| step | readable edition | `main` | original |
|---|---:|---:|---:|
| export (`leanexport`, mostly compression) | – | 11 min | – |
| `lcas scan` (fragments, self-check) | 170 s | 68 s | 61 min |
| `lcas report` | | | 13 s |
| `lcas classify` | | | 2 s |
| `lcas dom` | 0.9 s | | 9 s |
| `lcas balance` (every closure, exact) | 2.7 s | | 38 s |
| closure index on disk (as a dense matrix) | 476 MB (4.5 GB) | | 5.6 GB (161 GB) |
| bridges in con-ron | | 2 min 22 s | – |
| `lcas-viz` start, then the flow at the root / a split | | | 10 s, then 0.5 s / 3–14 ms |

## Caveats

- **Matches are exact, up to the stated abstractions.** Statements that are equal only after unfolding a definition, rewriting, or changing `≤` to `<` + `=` are not found. Near pairs are the only approximate signal.
- **Ties and the greedy component order only cause missed matches,** never false ones. Bridges kernel-check equal-statement and subsumption matches; near pairs and fragment matches are not bridged.
- **"Generated" is decided by name pattern** (`_simp_`, `_proof_`, `match_`, `eq_N`, …; for concepts also generated `inst…` instances and structure-field projections), and **"project" by namespace prefix** or by an explicit `--library` list. For the original, `lcas classify` builds that list by rules: 51,103 declarations had no other evidence and were decided by their dependencies.
- **The versions are not matched to each other.** They were built with different Lean versions (4.33.1 for the original, 4.35.0 for the readable edition, 4.37.0-rc1 for `main`), so the same Mathlib lemma hashes differently in each. Nothing here says which part of the original corresponds to which part of the readable edition.
- **Fragments see the elaborated term.** A `have` that a tactic elaborated differently, or one inlined by the elaborator, can't be found.
- **Concept candidates are only listed.** The thresholds (15 theorems, 100 library uses for `[lib]`) are arbitrary, and whether a set deserves a name is a mathematical judgement. `.ilean` files cover only the built package, so declarations from dependencies have no location.
- **Redundancy isn't always a defect.** A without-loss-of-generality case lemma and its general form are both meant to be there.

## License

BSD 3-Clause; see [LICENSE](LICENSE).

The proof analysed here, and the declaration names, statements and docstrings visible in the screenshots and examples, come from [lsernau/grh-lean](https://github.com/lsernau/grh-lean) and its continuation [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis), both Apache License 2.0, Copyright 2026 Anthropic, PBC. Names from [Mathlib](https://github.com/leanprover-community/mathlib4) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti) are under their Apache License 2.0.

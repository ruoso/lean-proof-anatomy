# lcas-viz

**Where does the weight of a large Lean proof sit, and how do its parts depend on each other?**

`lcas-viz` is a desktop viewer for the dependency graph of a Lean 4 development. It shows:

- what each part of a proof brings on its own;
- what parts share with each other;
- which lemmas are the real forks;
- how the code's folders map onto that structure.

Everything is counted in **nodes**. A node is one piece of content: a theorem's canonical statement, or a definition's content, however many names it was declared under. Names are only labels (see [the technique](#1-the-content-graph)).

It was built to study the machine-generated Lean proof of the Riemann Hypothesis (Levent Alpöge with Claude). The screenshots and figures below are from the community-maintained version, [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) `main` at `77e12824` (16 December 2026), which began as the human-readable edition ([lsernau/grh-lean](https://github.com/lsernau/grh-lean)). That proof is 254,226 declarations including its libraries. They are 223,112 distinct nodes, of which 40,009 are project code and 27,601 have a hand-written project name. Nothing in the viewer is specific to that proof.

![The flow view at the root of the proof](docs/img/flow.png)

*The whole proof as a flow, coloured by source folder. `star_inequality` splits into the Determinant/Twist branch (30,626 project nodes), whose two big Congruences and OneLift sub-branches are visible next to it, and the smaller Reduction pieces at the bottom. A shared node such as `Data.adjoint_glue_goodLift` appears once, with a band from each of its 2 users.*

The docs that come with the proof give its logical skeleton: Theorems A, B, C, then `star_inequality`, then `grh`. This tool adds what the docs can't state:
- **sizes**;
- **what each part needs on its own versus shares**;
- **where the forks are**.

For example:
- **The lower bound (Theorem C) is most of the proof.** Under `star_inequality`, `integral_forms_long` brings 19,129 project nodes that nothing else needs. Theorem B brings 607 and Theorem A 77. Everything else is shared.
- **The two halves of the lower bound meet at one lemma,** `exists_hasSmallRatios_heightLe_liftDeterminant_div`. It is the most balanced node in the proof: its two children bring 13,828 (Congruences) and 7,900 (OneLift) nodes of their own.
- **A, B and C share about 14,200 nodes through a definition.** `Data.normalizedPoincare` is defined through `projectedPoincare` and `scaledInclusion` from `seesawConst := (seesaw_identity …).choose` (`New/Reduction/ShortAndEnough.lean`), which pulls the whole seesaw proof into the definition.

## Views

### Split: what each child brings

![Split view of star_inequality](docs/img/split.png)

The Split view shows a node's direct dependencies, its **children**, one bar each. Each bar has two parts:
- **exclusive** (dark): what is reachable only through this child;
- **shared** (light): what other children also reach.

The numbers read *exclusive / closure*. Clicking a row opens that child's split; right-clicking shows it in the detail panel without moving.

The *Sharing and overlap* section has two parts:
- a histogram of how many children reach each node;
- a heat-map of the overlap between the 12 largest children, as a share of the smaller child's closure.

Each row's small colour chip and grey text give its source folder.

![Split view at the fork](docs/img/split-fork.png)

*The fork: 21,730 of 34,739 project nodes are exclusive to one child. The proof genuinely splits in two here, unlike at `star_inequality` above, where most of the closure is shared.*

### Overview: the dominator tree

![Overview: the dominator tree from the root](docs/img/overview.png)

This is an icicle of the dominator tree. Node *d* dominates *x* if every dependency path from the root to *x* passes through *d*. Each block holds what is reachable only through it, and its width is that count. The top of the tree is the proof's spine: `riemannHypothesis → grh → … → star_inequality`. (`grh` is shown as `LFunction_ne_zero_of_half_lt_re`, the name `Main.lean` gives the same statement.) Click a block to focus on it, or double-click to open its split.

### Flow: the closure as a Sankey diagram

![Hovering a band in the flow view](docs/img/flow-band.png)

The Flow view treats the focus as a fresh starting point and lays out everything it depends on, left to right.
- **Which nodes appear.** A dependency is shown if its project closure is at least a chosen share of its parent's ("Show children from", default 5%).
- **Hidden nodes.** Everything not shown belongs to its **lowest shown ancestors**: the shown nodes that need it with no shown node below them that also needs it. If there are several, it is split equally. This depends only on what reaches what, so a proof that mentions a lemma and also that lemma's own dependency gets no extra share.
- **Shared nodes.** A node used by several shown nodes appears **once**, one column after its deepest user, with a band from each user. Bands may skip columns.
- **Chains.** A step where one child carries almost everything (default ≥ 75%) collapses into a `first › (k) › last` chain.
- **Hovering** a band shows what it carries; hovering a node explains its height. The sliders set the threshold, the collapse level, the columns and the maximum number of nodes.

### Ranking: where the proof is balanced

![The balance ranking, filtered to the Congruences folder](docs/img/ranking.png)

The Ranking view lists every project node with a hand-written name by **balance**: its project closure minus that of its largest child. A high balance means the node needs a lot beyond its biggest part, i.e. it really combines things. A thin wrapper around one lemma scores 0. The filter matches names and folder paths; above it is filtered to `Congruences`, which has 1,868 such nodes.

### Everywhere

- **Detail panel:**
  - file and line, docstring and statement, read from the Lean sources;
  - dominator facts and balance;
  - the node's other names: every declaration with the same canonical statement or content;
  - direct users.
- **Search:** by any of a node's names.
- **Breadcrumb:** the dominator chain of the current node.
- **Navigation:** back and forward.
- **"Project only":** counts only project nodes; switch it off to include Mathlib.
- **Folder colours:** the source tree coloured as nested hue ranges (see below). Overview and Flow can colour by balance instead.

## Technique

The viewer reads the output of [`lcas`](../lcas), which turns a Lean export into a dependency graph plus content hashes. The analyses run at startup, about 4 s for this proof, or in a background thread when you navigate.

### 1. The content graph

`lcas scan` streams a `lean4export` NDJSON export, 82 million lines for this proof, in about a minute.
- It writes one row per declaration (`decls.tsv`).
- It writes one edge from each declaration to every constant its type or value mentions (`edges.bin`): 9.5 million edges here.
- The export lists every declaration after its dependencies.

The viewer doesn't work on declarations but on **content nodes** (`lcas::nodes`):
- a theorem is its canonical statement;
- anything else is its content hash.

Declarations with the same content are one node. A node's edges are those of its first declaration, so the graph is acyclic and node order is a topological order: 223,112 nodes and 11.1 million edges here. Every algorithm below relies on that order.

Lean's generated declarations (`foo.eq_1`, `foo.match_2`, `foo._proof_3`, …) are nodes like any other. They are not attributed to an owner by name, since Lean shares one helper between several definitions when their contents agree.

Names are only chosen when something is displayed. A node is shown under the first, in export order, of its hand-written library names, then its hand-written project names, then its generated names. The detail panel lists the others. A node counts as project code if its first declaration is.

### 2. Exclusive and shared parts: set algebra on the children's closures

Every node's closure is stored exactly in the closure index (see [4](#4-exact-closures-a-stack-of-bitmaps)). Splitting *v* among its children never walks the graph. It reads the children's closures, 64 node ids at a time, and adds them into bit-sliced counters, so every bit gets the number of children that reach it:
- a node reached by one child is **exclusive** to that child;
- a node reached by more than one is **shared**.

The counters give the sharing histogram directly, and ANDs of the 12 largest children give the overlap heat-map. At the root of the original machine-written proof (1.1 million nodes) this takes 3 ms, against 0.6 s for a traversal of the closure. Tests check it against that traversal.

### 3. Dominators

The dominator tree, behind the Overview and the detail panel's dominator facts, is computed with the semi-NCA algorithm over the whole graph, taking about 0.3 s. A node's dominated count is the size of its subtree. This differs from its closure: what a node shares with others belongs to a common dominator higher up.

### 4. Exact closures: a stack of bitmaps

The graph is acyclic and a node's own part is the node itself, so what *v*'s children reach together is *v*'s closure without *v*. Balance therefore needs only one number per node, the size of its project closure:

> balance(*v*) = |closure(*v*)| − [*v* is project] − max over children *c* of |closure(*c*)|

`lcas::closure` computes the closure sizes of every node exactly, in blocks of 16,384 bits (node ids):
- For each block, one pass over the nodes in id order gives every node the row of block bits it reaches: the OR of its children's rows, plus its own bit. The row popcounts are added to the counts, and the block is discarded.
- Nodes below the block can't reach it, so they are skipped. Nodes that reach nothing in the block get no row. A node outside the block with a single non-empty child shares that child's row.
- Rows live in a sparse file per thread, mapped into memory. Blocks are independent and run in parallel.

The same pass keeps every closure, in a **closure index** (`closure.idx`). It is a stack of increasingly precise bitmaps over node ids, in memory-mapped files:

1. per node, which regions (blocks of 16,384 ids) it reaches anything in;
2. per node and region, which sub-regions of 4,096 ids;
3. per sub-region, which of its 64-bit words are non-empty;
4. the non-empty words.

A finer level is read only where the coarser one has something. Closures cluster by id: a non-empty word has 39 of its 64 bits set on average. So the index is 476 MB for this proof, and 5.6 GB for the original machine-written export, whose dense matrix would be 161 GB. A node whose closure in a region equals a single child's shares that child's row.

The sizes are saved as `closure.bin` and the index next to it, in the output directory. `lcas balance` writes both, and the viewer loads them, or builds and saves them on first start. Building takes about 3 s for this proof, and 38 s for the original (1.1 million nodes, 99 million edges). The flow view uses the sizes to decide which nodes are large enough to show, and the index to give each hidden node to its owners (below).

### 5. The flow layout: levels first, then bands

The flow diagram is computed in two phases.

1. **Choose what to show, and where.** Starting at the focus, visible nodes are added largest first. A candidate qualifies if its project closure is at least θ of its parent's and at least 0.25% of the focus's, up to a node budget.
   - Two visible nodes are linked when one reaches the other and no third visible node lies between them: the transitive reduction of reachability.
   - A node's column is its longest path from the focus, so a shared node lands after its deepest user.
   - A node with a single visible child that carries most of it, and has no other visible user, merges into a chain.
   - Nodes beyond the column limit are dropped.
2. **Compute the bands.** Each hidden node goes to its lowest visible ancestors, split equally among them. Nothing walks the graph: the visible nodes' closures are read from the closure index, 64 node ids at a time. For each hidden id, the set of visible nodes reaching it gives its lowest members directly.
   - A visible node's value is its own part plus an equal share of each visible child: V(v) = own(v) + Σ V(c) / users(c).
   - The band v → c carries V(c) / users(c).
   - By induction, every node's inflow equals its value and the focus holds exactly its whole closure. Tests check this on random graphs.

This takes about 0.1 s for this proof, and 0.5 s at the root of the original machine-written one (1.1 million nodes). The earlier rule gave a hidden node to every visible node with a path to it avoiding other visible nodes. That depended on incidental edges: at the root of the readable edition it moved half of the hidden mass, and it couldn't be computed from closures. Tests check that adding edges already implied by other paths changes nothing.

### 6. Folder colours at any depth

The source tree is coloured as nested hue ranges ("tree colours"):
- the top-level directories (`New`, `Lib`) split the hue circle;
- each directory splits its range among its subdirectories, at any depth, with gaps between siblings;
- deeper directories are slightly darker and more saturated, and adjacent siblings alternate in lightness.

Colours are computed in OKLCH for the light and dark themes separately.

Colour is only a hint at grouping. With 8 or 16 siblings, neighbouring colours are close: they pass the colour-blind separation check for `New`'s subfolders, but not the stricter normal-vision floor. So the folder path is always also shown as text.

### 7. Headless rendering

With `--shots`, the viewer never opens a window:
- egui is driven in-process, with synthetic input and a fixed 60 Hz clock, so animations and tooltip delays replay identically;
- the frames the script asks for are tessellated and rasterised by a small CPU renderer (premultiplied alpha, bilinear font atlas, top-left fill rule) into PNGs.

No display or GPU is needed, so the same images can be produced on a server or in CI.

## Usage

### Build

```sh
(cd lcas && cargo build --release -j 8)
(cd lcas-viz && cargo build --release -j 8)
```

Always give `-j` a number: an unbounded `-j` can start more compiler processes than the machine's memory can hold.

### Produce the input

Export the development with `lean4export`, in its NDJSON format version 3, then scan it:

```sh
zstd -dc export.ndjson.zst | lcas/target/release/lcas scan WORKDIR OUTDIR
```

- `WORKDIR` holds large scratch columns and must be on a real disk, not tmpfs.
- `OUTDIR` receives `decls.tsv`, `edges.bin` and the other `lcas` outputs.

### Run the viewer

```sh
lcas-viz/target/release/lcas-viz OUTDIR --project New. --src path/to/lean/src [--root riemannHypothesis]
```

| option | meaning |
|---|---|
| `--project PREFIX` | Name prefix of the project's own declarations (repeatable). Everything else counts as library. |
| `--library FILE` | Instead of prefixes: a file of library declaration names, one per line. Everything else counts as project. |
| `--src DIR` | Lean source root. Used for file:line, docstrings, statements and folder colours. |
| `--root NAME` | The top declaration. The default is `riemannHypothesis`. |
| `--dump-flow` | Print the root's flow diagram as text, without a window, then exit. |

Controls: click to open, right-click to select, double-click in the Overview and Flow to open a split, and the ◀ ▶ buttons go back and forward.

### Scripted, headless screenshots

```sh
lcas-viz OUTDIR --project New. --src SRC --shots DIR --script 'view flow; focus star_inequality; shot flow-star'
lcas-viz OUTDIR --project New. --src SRC --shots DIR --script-file my.script
```

Commands are separated by `;` or newlines, and `#` starts a comment:

```
view split|overview|flow|ranking     switch view
focus NAME                           open NAME everywhere (split, overview, flow, details)
select NAME                          show NAME in the detail panel only
search TEXT | rank-filter TEXT       fill the search box / the ranking filter
theme light|dark    proj on|off      sort closure|exclusive    overlap open|closed
theta PCT   collapse PCT   cols N   maxnodes N                  flow settings
colour folder|balance                colour mode of overview and flow
size W H                             set the canvas size (default 1500 950)
hover X Y   click X Y   rclick X Y   dblclick X Y   move the pointer / click (pixels)
wait N                               let N frames pass
shot NAME                            when the view is computed, save DIR/NAME.png
```

`shot` waits until the view's data has been computed. Hovering, searching and opening the overlap section wait for their animations, so a shot taken right after them is complete.

[`docs/screenshots.script`](docs/screenshots.script) regenerates every image in this README in about 6 seconds:

```sh
lcas-viz OUTDIR --project New. --src SRC --shots lcas-viz/docs/img --script-file lcas-viz/docs/screenshots.script
```

## Reading the numbers: caveats

- **Three different sizes.**
  - *Closure* (Split, Ranking) is everything a node depends on.
  - *Dominated* (Overview) is what is reachable only through it.
  - A flow node's *height* is its own hidden part plus shares of the nodes it uses, so it equals the closure only for the focus.
  
  Each view states which one it uses, and tooltips repeat it.
- **Counts include generated nodes.** The 40,004 project nodes under the root include Lean's generated ones, which appear as children in their own right (e.g. `Data.denominatorBudget.eq_1`). 27,601 project nodes have a hand-written name.
- **Definitions carry proofs.** A `def` built with `.choose` from a theorem depends on that theorem's whole proof. It then looks like a large shared definition, as `normalizedPoincare` does.
- **Source locations come from a text scan** of the Lean files, which finds 25,058 hand-written declarations. A node is placed by its shown name, then by its other names. The rest, mostly generated, take the most common folder among their users.
- **Balance is not a reading order.** It points to where the proof combines independent pieces, not to where to start reading.

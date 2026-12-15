//! 128-bit content hashes: BLAKE3 over a tagged encoding, truncated.
//! At ~1e9 distinct items the collision probability is ~1e-21.

pub type H = u128;

pub struct Hasher(blake3::Hasher);

impl Hasher {
    pub fn new(tag: &[u8]) -> Hasher {
        let mut h = blake3::Hasher::new();
        h.update(&[tag.len() as u8]);
        h.update(tag);
        Hasher(h)
    }
    pub fn u32(&mut self, x: u32) -> &mut Self {
        self.0.update(&x.to_le_bytes());
        self
    }
    pub fn h(&mut self, x: H) -> &mut Self {
        self.0.update(&x.to_le_bytes());
        self
    }
    pub fn bytes(&mut self, b: &[u8]) -> &mut Self {
        self.u32(b.len() as u32);
        self.0.update(b);
        self
    }
    pub fn hs(&mut self, xs: &[H]) -> &mut Self {
        self.u32(xs.len() as u32);
        for &x in xs {
            self.h(x);
        }
        self
    }
    pub fn done(&self) -> H {
        let out = self.0.finalize();
        u128::from_le_bytes(out.as_bytes()[..16].try_into().unwrap())
    }
}

pub fn hex(h: H) -> String {
    format!("{:032x}", h)
}

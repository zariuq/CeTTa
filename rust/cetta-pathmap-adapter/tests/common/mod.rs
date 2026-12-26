// Each test file uses its own part of this module.
#![allow(dead_code)]

pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> usize {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut value = self.0;
        value = (value ^ (value >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94d049bb133111eb);
        (value ^ (value >> 31)) as usize
    }

    pub fn keys(&mut self) -> Vec<Vec<u8>> {
        const BYTES: [u8; 6] = [0, 1, 2, 7, 128, 255];
        let count = self.next() % 18;
        (0..count)
            .map(|_| {
                let len = self.next() % 6;
                let mut key: Vec<_> = (0..len).map(|_| BYTES[self.next() % BYTES.len()]).collect();
                if self.next() % 3 == 0 {
                    let extra = self.next() % 150;
                    let byte = BYTES[self.next() % BYTES.len()];
                    key.extend(std::iter::repeat_n(byte, extra));
                }
                key
            })
            .collect()
    }
}

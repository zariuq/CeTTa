mod common;

use cetta_pathmap_adapter::product_val_count;
use common::Rng;
use pathmap::PathMap;
use pathmap::zipper::{
    ProductZipper, Zipper, ZipperIteration, ZipperMoving, ZipperPath, ZipperWriting,
};
use std::collections::BTreeSet;

/// A factor as two sets of strings: its values, and paths that need not hold one.
#[derive(Clone, Debug, Default)]
struct Factor {
    values: BTreeSet<Vec<u8>>,
    paths: BTreeSet<Vec<u8>>,
}

impl Factor {
    fn new(values: &[&str], paths: &[&str]) -> Self {
        let set = |items: &[&str]| items.iter().map(|item| item.as_bytes().to_vec()).collect();
        Self { values: set(values), paths: set(paths) }
    }

    fn trie(&self) -> PathMap<()> {
        let mut trie = PathMap::new();
        for path in &self.paths {
            trie.create_path(path);
        }
        for value in &self.values {
            trie.set_val_at(value, ());
        }
        trie
    }

    /// The paths that go no further. The root of a factor is never one of them.
    fn ends(&self) -> Vec<&Vec<u8>> {
        let all: Vec<_> = self.values.union(&self.paths).collect();
        let goes_on = |path: &Vec<u8>| {
            all.iter().any(|other| other.len() > path.len() && other.starts_with(path))
        };
        all.iter().copied().filter(|path| !path.is_empty() && !goes_on(path)).collect()
    }
}

/// Every value of a product. The model joins strings and uses neither tries nor zippers.
fn product(factors: &[Factor]) -> BTreeSet<Vec<u8>> {
    let Some((first, later)) = factors.split_first() else {
        return BTreeSet::new();
    };
    let mut all = first.values.clone();
    let later = product(later);
    for end in first.ends() {
        // A value at the root of a later factor is hidden by the end it would stand on.
        for rest in later.iter().filter(|rest| !rest.is_empty()) {
            all.insert([end.as_slice(), rest].concat());
        }
    }
    all
}

fn check(factors: &[Factor], focus: &[u8]) {
    let tries: Vec<_> = factors.iter().map(Factor::trie).collect();
    let mut zipper = ProductZipper::new(
        tries[0].read_zipper(),
        tries[1..].iter().map(|trie| trie.read_zipper()),
    );
    zipper.descend_to(focus);
    let expected = product(factors).iter().filter(|value| value.starts_with(focus)).count() as u64;
    assert_eq!(
        product_val_count(&zipper, &tries),
        Some(expected),
        "focus {focus:?} of {factors:?}"
    );
    if zipper.path_exists() {
        let mut walked = u64::from(zipper.is_val());
        while zipper.to_next_val() && zipper.path().starts_with(focus) {
            walked += 1;
        }
        assert_eq!(walked, expected, "walk from {focus:?} of {factors:?}");
    }
}

#[test]
fn a_product_counts_the_focus_factor_and_a_copy_of_the_rest_at_every_end() {
    let factors = [
        Factor::new(&["a", "ab", "ac"], &[]),
        Factor::new(&["x", "yz"], &[]),
        Factor::new(&["1", "2", "3"], &[]),
    ];
    // 3 values, 2 ends, and behind each end 2 values with 3 more behind each of them.
    assert_eq!(product(&factors).len(), 3 + 2 * (2 + 2 * 3));
    for focus in ["", "a", "ab", "abx", "aby", "abyz", "abyz2", "abyz9", "ad", "b"] {
        check(&factors, focus.as_bytes());
    }
}

#[test]
fn paths_without_values_lead_on_and_empty_factors_end_the_product() {
    let open = Factor::new(&["a"], &["b", "cd"]);
    let empty = Factor::default();
    let only_root = Factor::new(&[""], &[]);
    let last = Factor::new(&["", "x", "y"], &["z"]);
    for factors in [
        vec![open.clone(), last.clone()],
        vec![open.clone(), empty.clone(), last.clone()],
        vec![open.clone(), only_root.clone(), last.clone()],
        vec![empty, last.clone()],
        vec![only_root, last.clone()],
        vec![last.clone(), open, last],
    ] {
        for focus in ["", "a", "b", "c", "cd", "ax", "cdy", "zz", "z", "x", "xa", "xcdy"] {
            check(&factors, focus.as_bytes());
        }
    }
}

#[test]
fn random_products_agree_with_sets_of_strings() {
    let mut rng = Rng(0x9c01_2026_1225);
    for _ in 0..4096 {
        let factors: Vec<_> = (0..2 + rng.next() % 3)
            .map(|_| {
                let mut keys = || {
                    let count = rng.next() % 5;
                    (0..count)
                        .map(|_| (0..rng.next() % 4).map(|_| b"abc"[rng.next() % 3]).collect())
                        .collect()
                };
                let (values, mut paths): (BTreeSet<Vec<u8>>, BTreeSet<Vec<u8>>) = (keys(), keys());
                paths.remove(&Vec::new());
                Factor { values, paths }
            })
            .collect();
        let values: Vec<_> = product(&factors).into_iter().collect();
        for _ in 0..8 {
            let mut focus = match values.len() {
                0 => Vec::new(),
                count => values[rng.next() % count].clone(),
            };
            focus.truncate(rng.next() % (focus.len() + 1));
            if rng.next() % 4 == 0 {
                focus.push(b"abc"[rng.next() % 3]);
            }
            check(&factors, &focus);
        }
    }
}

/// Every level holds the level below it twice, so few nodes carry 2^levels values.
fn doubled(levels: usize) -> PathMap<()> {
    let mut trie = PathMap::new();
    trie.set_val_at(b"a", ());
    trie.set_val_at(b"b", ());
    for _ in 1..levels {
        let mut next = PathMap::new();
        for byte in [b"a", b"b"] {
            next.write_zipper_at_path(byte).graft_map(trie.clone());
        }
        trie = next;
    }
    trie
}

#[test]
fn shared_subtries_are_counted_once_and_a_number_beyond_64_bits_is_reported() {
    let half = doubled(31);
    let count = |factors: &[PathMap<()>], focus: &[u8]| {
        let mut zipper = ProductZipper::new(
            factors[0].read_zipper(),
            factors[1..].iter().map(|trie| trie.read_zipper()),
        );
        zipper.descend_to(focus);
        product_val_count(&zipper, factors)
    };
    let two = [half.clone(), half.clone()];
    assert_eq!(count(&two, b""), Some((1 << 31) + (1 << 62)));
    assert_eq!(count(&two, b"ab"), Some((1 << 29) + (1 << 60)));
    assert_eq!(count(&two, &[b'a'; 40]), Some(1 << 22));
    let three = [half.clone(), half.clone(), half];
    assert_eq!(count(&three, b""), None);
    assert_eq!(count(&three, &[b'a'; 31]), Some(1 + (1 << 31) + (1 << 62)));
}

#[test]
fn a_suffix_without_a_copy_may_have_any_size() {
    let half = doubled(31);
    let count = |factors: &[PathMap<()>], focus: &[u8]| {
        let mut zipper = ProductZipper::new(
            factors[0].read_zipper(),
            factors[1..].iter().map(|trie| trie.read_zipper()),
        );
        zipper.descend_to(focus);
        product_val_count(&zipper, factors)
    };
    // The last three factors together do not fit in 64 bits.
    let behind_nothing = [PathMap::new(), half.clone(), half.clone(), half.clone()];
    assert_eq!(count(&behind_nothing, b""), Some(0));
    let mut one = PathMap::new();
    one.set_val_at(b"x", ());
    let behind_an_empty_one = [one.clone(), PathMap::new(), half.clone(), half.clone(), half.clone()];
    assert_eq!(count(&behind_an_empty_one, b""), Some(1));
    // With one copy the size matters again.
    assert_eq!(count(&[one, half.clone(), half.clone(), half], b""), None);
}

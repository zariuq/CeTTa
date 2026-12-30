mod common;

use cetta_pathmap_adapter::product_val_count;
use common::Rng;
use pathmap::PathMap;
use pathmap::zipper::{
    ProductZipper, Zipper, ZipperIteration, ZipperMoving, ZipperPath, ZipperWriting,
};
use std::collections::BTreeSet;
use std::time::Instant;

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
    check_tries(factors, &factors.iter().map(Factor::trie).collect::<Vec<_>>(), focus);
}

fn check_tries(factors: &[Factor], tries: &[PathMap<()>], focus: &[u8]) {
    let mut zipper = ProductZipper::new(
        tries[0].read_zipper(),
        tries[1..].iter().map(|trie| trie.read_zipper()),
    );
    zipper.descend_to(focus);
    let expected = product(factors).iter().filter(|value| value.starts_with(focus)).count() as u64;
    assert_eq!(product_val_count(&zipper, tries), Some(expected), "focus {focus:?} of {factors:?}");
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

/// A factor whose trie holds the same nodes at several paths, some of which have a value.
fn random_shared(rng: &mut Rng) -> (Factor, PathMap<()>) {
    let mut parts: Vec<(Factor, PathMap<()>)> = [&["a"][..], &["b", "bca"]]
        .map(|values| Factor::new(values, &["c"]))
        .into_iter()
        .map(|part| (part.clone(), part.trie()))
        .collect();
    for _ in 0..4 {
        let (mut factor, mut trie) = (Factor::default(), PathMap::new());
        for first in b"abc" {
            if rng.next() % 4 == 0 {
                continue;
            }
            let mut key = vec![*first];
            key.extend((0..rng.next() % 3).map(|_| b"abc"[rng.next() % 3]));
            let (part, nodes) = &parts[rng.next() % parts.len()];
            trie.write_zipper_at_path(&key).graft_map(nodes.clone());
            if rng.next() % 2 == 0 {
                trie.set_val_at(&key, ());
                factor.values.insert(key.clone());
            }
            let below = |path: &Vec<u8>| [key.as_slice(), path].concat();
            factor.values.extend(part.values.iter().map(below));
            factor.paths.extend(part.paths.iter().map(below));
        }
        if !factor.paths.is_empty() {
            parts.push((factor, trie));
        }
    }
    parts.pop().unwrap()
}

#[test]
fn random_products_with_shared_nodes_agree_with_sets_of_strings() {
    let mut rng = Rng(0x9c01_2026_1230);
    for _ in 0..1024 {
        let (mut first, trie) = random_shared(&mut rng);
        let mut tries = vec![trie];
        let last = Factor::new(&["x", "xy"], &["z"]);
        tries.push(last.trie());
        for root in [false, true] {
            if root {
                first.values.insert(Vec::new());
                tries[0].set_val_at(b"", ());
            }
            let factors = [first.clone(), last.clone()];
            let paths: Vec<_> = first.values.iter().chain(&first.paths).collect();
            check_tries(&factors, &tries, b"");
            for _ in 0..4 {
                let path = paths[rng.next() % paths.len()];
                check_tries(&factors, &tries, &path[..rng.next() % (path.len() + 1)]);
            }
        }
    }
}

/// Every level holds the level below it twice, so few nodes carry 2^levels values.
fn doubled(levels: usize) -> PathMap<()> {
    let mut trie = PathMap::new();
    trie.set_val_at(b"a", ());
    trie.set_val_at(b"b", ());
    twice(trie, levels - 1)
}

fn twice(trie: PathMap<()>, levels: usize) -> PathMap<()> {
    under(trie, levels, &[b"a".to_vec(), b"b".to_vec()], false)
}

/// Every level holds the level below it under each of the keys, and a value there if `inner`.
fn under(mut trie: PathMap<()>, levels: usize, keys: &[Vec<u8>], inner: bool) -> PathMap<()> {
    for _ in 0..levels {
        let mut next = PathMap::new();
        for key in keys {
            next.write_zipper_at_path(key).graft_map(trie.clone());
            if inner {
                next.set_val_at(key, ());
            }
        }
        trie = next;
    }
    trie
}

fn count(factors: &[PathMap<()>], focus: &[u8]) -> Option<u64> {
    let mut zipper = ProductZipper::new(
        factors[0].read_zipper(),
        factors[1..].iter().map(|trie| trie.read_zipper()),
    );
    zipper.descend_to(focus);
    product_val_count(&zipper, factors)
}

#[test]
fn shared_subtries_are_counted_once_and_a_number_beyond_64_bits_is_reported() {
    let half = doubled(31);
    let two = [half.clone(), half.clone()];
    assert_eq!(count(&two, b""), Some((1 << 31) + (1 << 62)));
    assert_eq!(count(&two, b"ab"), Some((1 << 29) + (1 << 60)));
    assert_eq!(count(&two, &[b'a'; 40]), Some(1 << 22));
    let three = [half.clone(), half.clone(), half];
    assert_eq!(count(&three, b""), None);
    assert_eq!(count(&three, &[b'a'; 31]), Some(1 + (1 << 31) + (1 << 62)));
}

#[test]
fn what_has_no_copy_may_have_any_size() {
    let half = doubled(31);
    let one = Factor::new(&["x"], &[]).trie();
    let end = Factor::new(&[], &["x"]).trie();
    let nothing = PathMap::new();
    // The last three factors have more than 2^64 values together, and no end to stand on.
    let large = [half.clone(), half.clone(), half];
    let behind = |first: &[&PathMap<()>]| -> Vec<PathMap<()>> {
        first.iter().copied().chain(&large).cloned().collect()
    };
    assert_eq!(count(&behind(&[&nothing]), b""), Some(0));
    assert_eq!(count(&behind(&[&one, &nothing]), b""), Some(1));
    assert_eq!(count(&behind(&[&one, &nothing]), b"x"), Some(1));
    assert_eq!(count(&behind(&[&one]), b""), None);
    assert_eq!(count(&behind(&[&one]), b"x"), None);
    assert_eq!(count(&behind(&[&one]), b"y"), Some(0));
    // 2^64 ends without a value, with nothing or with one value behind each of them.
    let ends = twice(end, 64);
    assert_eq!(count(&[ends.clone(), nothing], b""), Some(0));
    assert_eq!(count(&[one.clone(), ends.clone()], b""), Some(1));
    assert_eq!(count(&[ends.clone(), one.clone()], b""), None);
    assert_eq!(count(&[ends, one], b"a"), Some(1 << 63));
}

#[test]
fn the_largest_number_of_64_bits_fits_and_the_next_one_does_not() {
    let one = Factor::new(&["x"], &[]).trie();
    let two = doubled(1);
    let end = Factor::new(&[], &["x"]).trie();
    // One value, and at it 63 times two ends with a value: 1 + (2^64 - 2).
    let mut factors = vec![one];
    factors.extend(std::iter::repeat_n(two.clone(), 63));
    assert_eq!(count(&factors, b""), Some(u64::MAX));
    factors.pop();
    factors.insert(0, two);
    assert_eq!(count(&factors, b""), None);
    // The same number in one factor: 1 + 2 + 4 + ... + 2^63. A value at its root is hidden
    // behind an end.
    let mut full = PathMap::new();
    full.set_val_at([0], ());
    for levels in 1..64 {
        full.write_zipper_at_path(&[levels]).graft_map(doubled(levels.into()));
    }
    assert_eq!(count(&[end.clone(), full.clone()], b""), Some(u64::MAX));
    full.set_val_at(b"", ());
    assert_eq!(count(&[end, full.clone()], b""), Some(u64::MAX));
    assert_eq!(count(&[full.clone()], b""), None);
    assert_eq!(count(&[full], &[63]), Some(1 << 63));
}

/// How many times longer the count of the second trie takes: the best of several runs of each.
fn growth(tries: [(PathMap<()>, u64); 2]) -> f64 {
    let mut best = [f64::INFINITY; 2];
    for _ in 0..30 {
        for ((trie, expected), best) in tries.iter().zip(&mut best) {
            let factors = [trie.clone(), PathMap::new()];
            let start = Instant::now();
            assert_eq!(count(&factors, b""), Some(*expected));
            *best = best.min(start.elapsed().as_secs_f64());
        }
    }
    best[1] / best[0]
}

#[test]
fn the_work_follows_the_nodes_and_not_the_paths_that_lead_to_them() {
    let end = Factor::new(&["x"], &[]).trie();
    // Twice as many levels are twice as many nodes, and 256 times as many paths.
    for length in [1, 5, 200] {
        for inner in [false, true] {
            let keys = [vec![b'a'; length], vec![b'b'; length]];
            let grown = growth([8, 16].map(|levels| {
                let values = if inner { (3 << levels) - 2 } else { 1 << levels };
                (under(end.clone(), levels, &keys, inner), values)
            }));
            assert!(grown < 8.0, "keys of {length} bytes, inner values {inner}: {grown:.2}");
        }
    }
    // Four times as many paths lead to one way without a fork, which is four times as long.
    let grown = growth([32, 128].map(|paths| {
        let way = under(end.clone(), paths, &[vec![b'w'; 60]], false);
        let keys: Vec<_> = (0..paths).map(|path| vec![path as u8; 5]).collect();
        (under(way, 1, &keys, false), paths as u64)
    }));
    assert!(grown < 8.0, "one way under many paths: {grown:.2}");
}

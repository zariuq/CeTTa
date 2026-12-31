use pathmap::PathMap;
use pathmap::zipper::{
    PathObserver, ReadZipperUntracked, Zipper, ZipperConcrete, ZipperInfallibleSubtries,
    ZipperMoving, ZipperPath, ZipperProduct,
};
use std::collections::HashMap;

/// A number, or `None` if it does not fit in 64 bits.
type Count = Option<u64>;

fn sum(a: Count, b: Count) -> Count {
    a?.checked_add(b?)
}

/// Where there is none of the one, it does not matter how many there are of the other.
fn times(a: Count, b: Count) -> Count {
    if a == Some(0) || b == Some(0) { Some(0) } else { a?.checked_mul(b?) }
}

/// What a trie holds strictly below one of its paths.
#[derive(Clone, Copy)]
struct Below {
    values: Count,
    /// Paths that go no further. A product goes on in its next factor at each of them.
    ends: Count,
}

impl Below {
    fn and(self, other: Below) -> Below {
        Below { values: sum(self.values, other.values), ends: sum(self.ends, other.ends) }
    }

    fn with_values(self, more: u64) -> Below {
        Below { values: sum(self.values, Some(more)), ends: self.ends }
    }
}

/// The node of the trie at the zipper's path, if more than one path can lead to it. A value at the
/// path is kept beside the node and can differ from path to path.
fn shared_node(zipper: &ReadZipperUntracked<()>) -> Option<u64> {
    if !zipper.is_shared() || !zipper.is_val() {
        return zipper.shared_node_id();
    }
    let mut part = zipper.make_map();
    part.remove_val_at([], false);
    part.shared_node_id()
}

/// How many bytes a descent looks ahead.
const AHEAD: usize = 64;

/// The lengths of the steps of a descent. No step goes past the end of a node.
#[derive(Default)]
struct Steps(Vec<usize>);

impl PathObserver for Steps {
    fn descend_to(&mut self, path: &[u8]) {
        self.0.push(path.len());
    }

    fn ascend(&mut self, _: usize) {}
}

/// A way down the trie from a depth to the next fork.
struct Way {
    from: usize,
    /// The number of values on the way.
    values: u64,
    /// The shared nodes on the way, each with the number of values as far as its path.
    nodes: Vec<(u64, u64)>,
    /// The branches of the fork, how many of them are summed up, and their sum.
    branches: usize,
    done: usize,
    below: Below,
}

impl Way {
    fn new(from: usize, values: u64) -> Self {
        let below = Below { values: Some(0), ends: Some(0) };
        Way { from, values, nodes: Vec::new(), branches: 0, done: 0, below }
    }

    fn of_branch(zipper: &mut ReadZipperUntracked<()>, index: usize) -> Self {
        let from = zipper.depth();
        zipper.descend_indexed_byte(index);
        Way::new(from, u64::from(zipper.is_val()))
    }

    /// Goes on until it is known what is below, or to the next fork.
    fn descend(
        &mut self,
        zipper: &mut ReadZipperUntracked<()>,
        known: &HashMap<u64, Below>,
    ) -> Option<Below> {
        let mut ahead = Steps::default();
        loop {
            if let Some(node) = shared_node(zipper) {
                if let Some(below) = known.get(&node) {
                    return Some(*below);
                }
                self.nodes.push((node, self.values));
            }
            if let Some(step) = ahead.0.pop() {
                zipper.descend_until_max_bytes(step);
            } else {
                match zipper.child_count() {
                    0 => return Some(Below { values: Some(0), ends: Some(1) }),
                    1 => {
                        // Each node on the way may be known, so this goes back to the end of the
                        // first step.
                        zipper.descend_until_max_bytes_observed(AHEAD, &mut ahead);
                        ahead.0.reverse();
                        ahead.0.pop();
                        zipper.ascend(ahead.0.iter().sum());
                    }
                    branches => {
                        self.branches = branches;
                        return None;
                    }
                }
            }
            self.values += u64::from(zipper.is_val());
        }
    }
}

/// Sums up what is below a path. What is below a node depends on the node alone, so it is summed up
/// once and then known at every path that leads there (Lean: `Memo.Recursion.fill_spec`). The work
/// follows the size of the trie in memory and not the number of its paths.
fn below(factor: &PathMap<()>, path: &[u8]) -> Below {
    let mut zipper = factor.read_zipper_at_path(path);
    let mut way = Way::new(zipper.depth(), 0);
    if zipper.child_count() == 0 {
        return way.below;
    }
    let mut known = HashMap::new();
    let mut above = Vec::new();
    loop {
        let Some(mut below) = way.descend(&mut zipper, &known) else {
            above.push(way);
            way = Way::of_branch(&mut zipper, 0);
            continue;
        };
        loop {
            for (node, values) in way.nodes {
                known.insert(node, below.with_values(way.values - values));
            }
            zipper.ascend(zipper.depth() - way.from);
            let branch = below.with_values(way.values);
            let Some(mut fork) = above.pop() else {
                return branch;
            };
            fork.below = fork.below.and(branch);
            fork.done += 1;
            if fork.done < fork.branches {
                way = Way::of_branch(&mut zipper, fork.done);
                above.push(fork);
                break;
            }
            below = fork.below;
            way = fork;
        }
    }
}

/// The number of values at or below the focus of a product.
///
/// `focus` is a product of `factors`, in this order. Below the focus it holds the values of the
/// focus's own factor, and at every end of a path there a full copy of the factors that follow.
/// The count adds and multiplies per factor; it does not walk the product. `None` says that the
/// number does not fit in 64 bits, and never only that a part does not of which there is no copy
/// (Lean: `BridgeProductMeasure.Bounded.exact_focus`).
pub fn product_val_count<Z>(focus: &Z, factors: &[PathMap<()>]) -> Option<u64>
where
    Z: ZipperProduct + ZipperPath,
{
    let index = focus.focus_factor();
    let start = match index {
        0 => 0,
        _ => focus.path_indices()[index - 1],
    };
    let path = &focus.path()[start..];
    let here = factors[index].read_zipper_at_path(path);
    if !here.path_exists() {
        return Some(0);
    }
    let mut copy = Some(0);
    for factor in factors[index + 1..].iter().rev() {
        let below = below(factor, &[]);
        copy = sum(below.values, times(below.ends, copy));
    }
    let below = below(&factors[index], path).with_values(u64::from(here.is_val()));
    let is_end = here.child_count() == 0 && !path.is_empty();
    let ends = sum(below.ends, Some(u64::from(is_end)));
    sum(below.values, times(ends, copy))
}

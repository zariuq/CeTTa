use pathmap::PathMap;
use pathmap::morphisms::Catamorphism;
use pathmap::zipper::{Zipper, ZipperPath, ZipperProduct};

/// What a trie holds strictly below one of its paths.
#[derive(Clone, Copy, Default)]
struct Below {
    values: u64,
    /// Paths that go no further. A product goes on in its next factor at each of them.
    ends: u64,
}

fn below(factor: &PathMap<()>, path: &[u8]) -> Option<Below> {
    let focus = factor.read_zipper_at_path(path);
    if focus.child_count() == 0 {
        return Some(Below::default());
    }
    let own = u64::from(focus.is_val());
    // Subtries that several paths share are counted once and added for each path.
    let from_focus = focus
        .into_cata_jumping_cached_fallible(|_, children: &mut [Below], value, _| {
            let mut sum = Below {
                values: u64::from(value.is_some()),
                ends: u64::from(children.is_empty()),
            };
            for child in children.iter() {
                sum.values = sum.values.checked_add(child.values).ok_or(())?;
                sum.ends = sum.ends.checked_add(child.ends).ok_or(())?;
            }
            Ok::<_, ()>(sum)
        })
        .ok()?;
    Some(Below { values: from_focus.values - own, ends: from_focus.ends })
}

/// The number of values in `ends` copies of a suffix. Without a copy its size does not matter,
/// also if it does not fit in 64 bits (`None`).
fn copies(ends: u64, suffix: Option<u64>) -> Option<u64> {
    if ends == 0 { Some(0) } else { suffix?.checked_mul(ends) }
}

/// The number of values at or below the focus of a product.
///
/// `focus` is a product of `factors`, in this order. Below the focus it holds the values of the
/// focus's own factor, and at every end of a path there a full copy of the factors that follow.
/// The count adds and multiplies per factor; it does not walk the product. `None` says that the
/// number does not fit in 64 bits.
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
    let mut copy = Some(0u64);
    for factor in factors[index + 1..].iter().rev() {
        copy = below(factor, &[])
            .and_then(|below| copies(below.ends, copy)?.checked_add(below.values));
    }
    let below = below(&factors[index], path)?;
    let is_end = here.child_count() == 0 && !path.is_empty();
    copies(below.ends + u64::from(is_end), copy)?
        .checked_add(below.values)?
        .checked_add(u64::from(here.is_val()))
}

//! Symbols of more than 63 bytes.
//!
//! A path holds a shorter symbol itself. Of a longer one it holds a number computed from the
//! text, so that the symbol is the same in every space, process and file. A table gives the text
//! back, and a file carries the texts of the numbers in it.

use crate::with_mork_access;
use mork::space::Space;
use mork_expr::{Expr, ExprZipper};
use pathmap::PathMap;
use pathmap::arena_compact::ArenaCompactTree;
use pathmap::zipper::{ZipperIteration, ZipperPath};
use std::collections::HashMap;
use std::path::Path;
use std::sync::{LazyLock, PoisonError, RwLock};
use xxhash_rust::xxh3::xxh3_128;

/// A hash of the text behind a byte that does not occur in UTF-8, so that neither a text nor one
/// of MORK's binary numbers is taken for the number of a symbol.
pub(crate) type SymbolNumber = [u8; 17];
const MARK: u8 = 0xFF;

/// The texts of the numbers that this process has met. They stay until it ends.
static KNOWN: LazyLock<RwLock<HashMap<SymbolNumber, &'static [u8]>>> =
    LazyLock::new(Default::default);

fn number_of(text: &[u8]) -> SymbolNumber {
    let mut number = [MARK; 17];
    number[1..].copy_from_slice(&xxh3_128(text).to_be_bytes());
    number
}

fn is_number(symbol: &[u8]) -> bool {
    symbol.len() == 17 && symbol[0] == MARK
}

fn known_text(number: &[u8]) -> Option<&'static [u8]> {
    KNOWN.read().unwrap_or_else(PoisonError::into_inner).get(number).copied()
}

/// The number of a symbol whose text will be asked for again.
pub(crate) fn symbol_number(text: &[u8]) -> SymbolNumber {
    let number = number_of(text);
    let known = known_text(&number).unwrap_or_else(|| {
        let mut table = KNOWN.write().unwrap_or_else(PoisonError::into_inner);
        *table.entry(number).or_insert_with(|| Box::leak(text.into()))
    });
    assert!(known == text, "two symbols of more than 63 bytes have the same number");
    number
}

/// The text of a symbol as a path holds it.
pub(crate) fn symbol_text(symbol: &[u8]) -> Result<&[u8], String> {
    if !is_number(symbol) {
        return Ok(symbol);
    }
    known_text(symbol)
        .ok_or_else(|| "the text of a symbol of more than 63 bytes is not known".to_string())
}

/// In a file the texts stand beside the atoms, below a byte that no atom starts with: MORK's
/// encoding does not use the leading bits 01, and its matcher does not follow them.
const TEXTS: u8 = 0b0100_0000;

/// Check a file's number and spelling without interning either in this process.
pub fn check_symbol_text(entry: &[u8]) -> bool {
    entry.split_at_checked(17)
        .is_some_and(|(number, text)| text.len() > 63 && number_of(text) == number)
}

/// Enters a text as a file holds it: behind its number.
fn enter_text(entry: &[u8]) -> Result<(), String> {
    match entry.split_at_checked(17) {
        Some((number, text)) if symbol_number(text) == number => Ok(()),
        _ => Err("the file holds a symbol of more than 63 bytes under a wrong number".to_string()),
    }
}

/// Writes atoms to an ACT file.
pub fn write_act(atoms: &PathMap<()>, path: &Path) -> Result<(), String> {
    let mut contents = atoms.clone();
    if !KNOWN.read().unwrap_or_else(PoisonError::into_inner).is_empty() {
        let mut zipper = atoms.read_zipper();
        while zipper.to_next_val() {
            let mut items = ExprZipper::new(Expr { ptr: zipper.path().as_ptr().cast_mut() });
            loop {
                if let Err(number) = items.item()
                    && is_number(number)
                {
                    contents.insert([&[TEXTS], number, symbol_text(number)?].concat(), ());
                }
                if !items.next() {
                    break;
                }
            }
        }
    }
    ArenaCompactTree::dump_from_zipper(contents.read_zipper(), |_| 0, path)
        .map(|_| ())
        .map_err(|error| error.to_string())
}

/// The atoms of an ACT file.
pub fn read_act(path: &Path) -> Result<PathMap<()>, String> {
    let file = ArenaCompactTree::open_mmap(path).map_err(|error| error.to_string())?;
    let mut atoms = PathMap::new();
    let mut zipper = file.read_zipper();
    while zipper.to_next_val() {
        match zipper.path() {
            [TEXTS, entry @ ..] => enter_text(entry)?,
            atom => drop(atoms.insert(atom, ())),
        }
    }
    Ok(atoms)
}

/// Lets MORK work on a space. The files that it opens bring the texts of their symbols.
pub fn run_in_space<T>(space: &mut Space, run: impl FnOnce(&mut Space) -> T) -> Result<T, String> {
    let opened_before = space.mmaps.len();
    let result = with_mork_access(|| run(space));
    if space.mmaps.len() > opened_before {
        for file in space.mmaps.values() {
            let mut texts = file.read_zipper_at_path(&[TEXTS]);
            while texts.to_next_val() {
                enter_text(texts.path())?;
            }
        }
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{bridge_expr_text, bridge_parse_expr_chunk};
    use mork_expr::{Tag, item_byte};

    fn atoms_of(text: &str) -> PathMap<()> {
        let atoms = bridge_parse_expr_chunk(text.as_bytes()).unwrap();
        atoms.iter().map(|atom| (atom, ())).collect()
    }

    fn texts_of(atoms: &PathMap<()>) -> Result<Vec<String>, String> {
        let mut found = Vec::new();
        let mut zipper = atoms.read_zipper();
        while zipper.to_next_val() {
            let expr = Expr { ptr: zipper.path().as_ptr().cast_mut() };
            found.push(String::from_utf8(bridge_expr_text(expr)?).unwrap());
        }
        found.sort();
        Ok(found)
    }

    fn file(name: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!("cetta-{}-{name}.act", std::process::id()))
    }

    /// The atom `(p TEXT)`, made without entering the text, as another process would write it.
    fn foreign_atom(text: &str) -> Vec<u8> {
        let mut atom = vec![item_byte(Tag::Arity(2)), item_byte(Tag::SymbolSize(1)), b'p'];
        atom.push(item_byte(Tag::SymbolSize(17)));
        atom.extend_from_slice(&number_of(text.as_bytes()));
        atom
    }

    #[test]
    fn a_symbol_entry_is_checked_with_its_own_text() {
        let text = [b'x'; 64];
        let mut entry = number_of(&text).to_vec();
        entry.extend_from_slice(&text);
        assert!(check_symbol_text(&entry));
        assert!(!check_symbol_text(&entry[..16]));
        assert!(!check_symbol_text(&entry[..entry.len() - 1]));
        entry[17] = b'y';
        assert!(!check_symbol_text(&entry));
    }

    #[test]
    fn a_long_symbol_keeps_its_text_in_every_space_that_receives_its_atom() {
        let (x, y) = ("x".repeat(64), "y".repeat(300));
        let a = atoms_of(&format!("(p {x}) (p short)"));
        let b = atoms_of(&format!("(p {y}) (p {x})"));
        let in_both = format!("(p {x})");
        assert_eq!(
            texts_of(&a.join(&b)).unwrap(),
            ["(p short)".to_string(), in_both.clone(), format!("(p {y})")]
        );
        assert_eq!(texts_of(&a.meet(&b)).unwrap(), [in_both]);
    }

    #[test]
    fn a_file_gives_back_the_atoms_written_to_it() {
        let mut source = "(short atom) $x (eight abcdefgh) (binary \0\0\0\0\0\0\0\u{1})".to_string();
        for i in 0..200 {
            let name = format!("{i}-{}", "n".repeat(60 + i));
            source += &format!(" {name} (p {name} (q {name} $v $v) a)");
        }
        let atoms = atoms_of(&source);
        let path = file("round-trip");
        write_act(&atoms, &path).unwrap();
        let read = read_act(&path).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(texts_of(&read), texts_of(&atoms));
        assert_eq!(read.val_count(), atoms.val_count());
        assert!(read.subtract(&atoms).is_empty() && atoms.subtract(&read).is_empty());
    }

    #[test]
    fn a_file_of_another_process_brings_the_texts_of_its_symbols() {
        let text = "met-only-in-a-file-".repeat(5);
        let atom = foreign_atom(&text);
        let mut contents = PathMap::new();
        contents.insert(&atom, ());
        let unexplained = contents.clone();
        assert!(texts_of(&unexplained).unwrap_err().contains("is not known"));
        contents.insert([&[TEXTS], &number_of(text.as_bytes())[..], text.as_bytes()].concat(), ());

        let path = file("foreign");
        ArenaCompactTree::dump_from_zipper(contents.read_zipper(), |_| 0, &path).unwrap();
        let read = read_act(&path).unwrap();
        assert_eq!(texts_of(&read).unwrap(), [format!("(p {text})")]);
        assert!(read.subtract(&atoms_of(&format!("(p {text})"))).is_empty());

        // A text below another symbol's number.
        contents.insert([&[TEXTS], &number_of(b"another")[..], b"text"].concat(), ());
        ArenaCompactTree::dump_from_zipper(contents.read_zipper(), |_| 0, &path).unwrap();
        assert!(read_act(&path).unwrap_err().contains("wrong number"));
        std::fs::remove_file(&path).unwrap();
    }

    #[test]
    fn threads_that_enter_symbols_together_find_every_text() {
        let threads: Vec<_> = (0..8)
            .map(|thread| {
                std::thread::spawn(move || {
                    for i in 0..400 {
                        // Half of the symbols are entered by all threads.
                        let owner = if i % 2 == 0 { 9 } else { thread };
                        let symbol = format!("{owner}/{i}/{}", "t".repeat(64 + i % 90));
                        let number = symbol_number(symbol.as_bytes());
                        assert_eq!(symbol_text(&number), Ok(symbol.as_bytes()));
                    }
                })
            })
            .collect();
        for thread in threads {
            thread.join().unwrap();
        }
    }
}

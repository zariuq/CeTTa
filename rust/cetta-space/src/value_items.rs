//! The value of a term under bindings, item by item.

use mork_expr::{Bindings, Expr, ExprEnv, Tag, byte_item};

/// One item of a value, in the order in which a term is written.
pub enum ValueItem {
    /// An expression with so many parts, which follow.
    Arity(u8),
    /// A symbol, as a term of its own.
    Symbol(Expr),
    /// A variable without a value: the side that it belongs to, and its number there.
    Variable((u8, u8)),
}

/// The value of a variable contains the variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ValueCycle;

/// Where the reading of one term stands.
struct Reading {
    at: *const u8,
    parts: usize,
    side: u8,
    variables: u8,
    value_of: Option<(u8, u8)>,
}

impl Reading {
    fn new(term: ExprEnv, value_of: Option<(u8, u8)>) -> Self {
        Reading {
            at: term.subsexpr().ptr,
            parts: 1,
            side: term.n,
            variables: term.v,
            value_of,
        }
    }
}

/// Reads a term and, where a bound variable stands, the value of that variable.
///
/// A variable's reading stays on the stack until its value has been read. So a cycle shows, and
/// the stack is never longer than there are variables, whatever the depth of the term.
pub struct ValueItems<'a> {
    bindings: &'a Bindings,
    readings: Vec<Reading>,
}

impl<'a> ValueItems<'a> {
    pub fn new(term: ExprEnv, bindings: &'a Bindings) -> Self {
        ValueItems {
            bindings,
            readings: vec![Reading::new(term, None)],
        }
    }
}

impl Iterator for ValueItems<'_> {
    type Item = Result<ValueItem, ValueCycle>;

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            let here = self.readings.last_mut()?;
            if here.parts == 0 {
                self.readings.pop();
                continue;
            }
            here.parts -= 1;
            let start = here.at;
            // SAFETY: the term is whole, and a part of it is still to come, which begins here.
            let item = byte_item(unsafe { *start });
            here.at = unsafe { start.add(1) };
            let variable = match item {
                Tag::Arity(arity) => {
                    here.parts += arity as usize;
                    return Some(Ok(ValueItem::Arity(arity)));
                }
                Tag::SymbolSize(size) => {
                    here.at = unsafe { here.at.add(size as usize) };
                    let symbol = Expr { ptr: start.cast_mut() };
                    return Some(Ok(ValueItem::Symbol(symbol)));
                }
                Tag::NewVar => {
                    let number = here.variables;
                    here.variables += 1;
                    (here.side, number)
                }
                Tag::VarRef(number) => (here.side, number),
            };
            let Some(value) = self.bindings.get(&variable) else {
                return Some(Ok(ValueItem::Variable(variable)));
            };
            if self.readings.iter().any(|reading| reading.value_of == Some(variable)) {
                self.readings.clear();
                return Some(Err(ValueCycle));
            }
            self.readings.push(Reading::new(*value, Some(variable)));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{bridge_unify, parse_single_expr};
    use mork_expr::item_byte;

    fn term(side: u8, bytes: &[u8]) -> ExprEnv {
        ExprEnv::new(side, Expr { ptr: bytes.as_ptr().cast_mut() })
    }

    /// The items as text: an expression opens with its number of parts.
    fn read(term: ExprEnv, bindings: &Bindings) -> Result<String, ValueCycle> {
        let mut out = Vec::new();
        for item in ValueItems::new(term, bindings) {
            out.push(match item? {
                ValueItem::Arity(arity) => format!("({arity}"),
                ValueItem::Symbol(symbol) => {
                    String::from_utf8(unsafe { &*symbol.symbol().unwrap() }.to_vec()).unwrap()
                }
                ValueItem::Variable((side, number)) => format!("${side}.{number}"),
            });
        }
        Ok(out.join(" "))
    }

    #[test]
    fn a_bound_variable_reads_as_its_value_wherever_it_stands() {
        let left = parse_single_expr(b"(f $x (g $y) $x $z)").unwrap();
        let right = parse_single_expr(b"(f (h $a $b) (g $a) (h k $b) $c)").unwrap();
        let bindings =
            bridge_unify(&mut vec![(term(0, &left), term(1, &right))]).expect("the two unify");
        let as_left = read(term(0, &left), &bindings).unwrap();
        assert!(as_left.starts_with("(5 f (3 h k $1.1 (2 g k (3 h k $1.1 $"), "{as_left}");
        assert_eq!(as_left, read(term(1, &right), &bindings).unwrap());
    }

    #[test]
    fn numbers_of_new_variables_go_on_after_a_value() {
        let left = parse_single_expr(b"(p $x $y $z)").unwrap();
        let right = parse_single_expr(b"(p $a (q $b $b) c)").unwrap();
        let bindings =
            bridge_unify(&mut vec![(term(0, &left), term(1, &right))]).expect("the two unify");
        let as_left = read(term(0, &left), &bindings).unwrap();
        assert!(as_left.ends_with("(3 q $1.1 $1.1 c"), "{as_left}");
    }

    #[test]
    fn a_term_may_be_of_any_depth() {
        let depth = 1_000_000;
        let mut bytes = Vec::with_capacity(3 * depth + 2);
        for _ in 0..depth {
            bytes.extend_from_slice(&[item_byte(Tag::Arity(2)), item_byte(Tag::SymbolSize(1)), b's']);
        }
        bytes.extend_from_slice(&[item_byte(Tag::SymbolSize(1)), b'z']);
        assert_eq!(ValueItems::new(term(0, &bytes), &Bindings::new()).count(), 2 * depth + 1);
    }

    #[test]
    fn a_value_that_contains_its_variable_is_a_cycle() {
        let looped = parse_single_expr(b"(s $x)").unwrap();
        let mut bindings = Bindings::new();
        bindings.insert((0, 0), term(0, &looped));
        assert_eq!(read(term(0, &looped), &bindings), Err(ValueCycle));
        // The same variable twice, side by side, is none.
        let twice = parse_single_expr(b"(p $x $x)").unwrap();
        let value = parse_single_expr(b"(s $y)").unwrap();
        let mut bindings = Bindings::new();
        bindings.insert((0, 0), term(1, &value));
        assert_eq!(
            read(term(0, &twice), &bindings).as_deref(),
            Ok("(3 p (2 s $1.0 (2 s $1.0"),
        );
    }
}

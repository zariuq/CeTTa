# How little can change a language?

An evaluator always quotes a call's arguments. Give it a new function that
only accepts an unquoted argument. Nothing happens. Give the original
evaluator an extra way to let that argument through. Still nothing happens.
Put both rules in the language and a call with no answers now returns True.

[The two rules](Mimics.module) are `Swallow` and `Leak`. The control imports
[SmallPeTTaValue](../../../langdef/basis/SmallPeTTaExtended.module) intact.
Each cell below is the whole bag of answers. Square brackets abbreviate
`Cons` and `Nil`.

| Judgment and inputs | Stock | Diet | Food | Fed |
| --- | --- | --- | --- | --- |
| `call Blue [Red]` | ∅ | True | ∅ | True |
| `evalArgs [Red]` | [Quote Red] | [Quote Red] | [Quote Red], [Red] | [Quote Red], [Red] |
| `value (Call Blue [Red])` | ∅ | ∅ | ∅ | True |
| `value (Call Blue [Quote Red])` | ∅ | ∅ | ∅ | ∅ |

The single edits are observable in their own helper judgments. Both stay
invisible at the surface in the call fragment below. Explicitly quoting Red
in the source does not trigger the leak, which matches the written Red.

The general rule for completed finite searches is in Mettapedia,
`GSLT.Compilation.AnswerSearch.PairedEdits.dormant`. When each change
only adds derivations at its own judgment and each alone leaves the
answer bag unchanged, the pair changes it exactly when the new producer
can supply the new consumer. Even an extra copy counts.

## Run it

From the repository root with a built CeTTa, try the example above or run
all fixed questions by omitting the family name. Change `petta` to `he` to
change the host while keeping the same object language.

```sh
./cetta --quiet --no-results --lang petta --profile extended tests/gslt/zoo/check.metta Mimics
```

The independent search needs Node and no packages. The first command finds
small distinguishing inputs on both hosts. The second runs the remaining
checks of the nine families and the binder substitutions as well. Pass
family names in place of `--all` for a smaller search.
`CETTA` selects an executable and `CETTA_LANG=petta` or `CETTA_LANG=he`
selects a single host.

```sh
node tests/gslt/zoo/search.mjs
node tests/gslt/zoo/search.mjs --all
```

The [voting example](consensus/Delivery.module) and
[asynchronous replies](consensus/Reply.module) have a separate reachability
test. It replays a path to two conflicting decisions, then checks whether one
execution can publish both a stale reply and a second reply. It also
tests a [question restored to its original wording](consensus/Revision.module).

```sh
./cetta --quiet --lang petta --profile extended tests/gslt/zoo/consensus/check.metta
```

## Two reads, three quotes

[Substitution](Substitution.module) gets its two variable-binding rules
directly from [Sequence](../../../langdef/basis/Sequence.module) and
[MatchBranches](../../../langdef/basis/MatchBranches.module). Each rule
either inserts a held value or exposes it to evaluation when read. Give
the identity body of Bind a triply quoted True, then pass its result to
the identity arm of Case. Use that result as a condition.

| Rule for Bind | Rule for Case | Condition after both reads | Chosen branch |
| --- | --- | --- | --- |
| Held | Held | Quote (Quote True) | False |
| Raw | Held | Quote True | False |
| Held | Raw | Quote True | False |
| Raw | Raw | True | True |

The first evaluation removes one quote. Each raw read removes another.
With two quotes a single replacement already changes the result. With
four, even both replacements leave the condition quoted.

For any sequence of these identity bodies, count the two kinds of
binding sites as `b` and `a`. Only the pair of changes flips the branch
exactly when the quote count `q` satisfies
`1 + max(b,a) < q ≤ 1 + b + a`. This follows from
`GSLT.Compilation.AnswerSearch.BindingEdits.interaction` in Mettapedia.
The branch is the observation here. A single change can already be
visible in the intermediate data.

[The test](substitution.metta) checks which declaration bodies changed.
It tries both truth values with zero through five quotes, each read alone
and both nesting orders, checking the intermediate value and the branch.

```sh
./cetta --quiet --no-results --lang petta --profile extended tests/gslt/zoo/substitution.metta
```

## Meet the inhabitants

| Family | What a small question reveals |
| --- | --- |
| [Choice](Choice.module) | Accountant returns Red twice. Once conceals that change and Collapse records it. Optimist gives failure a consolation prize, so `Else None Blue` loses Blue. Understudy also performs after a success. Pickpocket gives out one member alongside the bag. Bureaucrat asks for a success and its absence, an inert extra rule. |
| [Evaluation](Evaluation.module) | Shredder runs quoted code in addition to holding it. Sleepwalker stops Eval a step early. Gambler lets a missing condition select the first arm. The control checks that an unchosen Loop stays asleep. |
| [Aliases](Evaluation.module) | Unless exchanges the two arms of If and Frame renames Quote. The reader transports the existing inferences. Forgery lets any frame additionally claim True. |
| [Movement](Movement.module) | A new `C → A` edge gives A two paths from C. Stutter gets two by duplicating `B → A` instead. Admitting B and adding a shortcut have different effects on `opens (Box C)`. |
| [Scopes](Scopes.module) | One public fact changes two local reads into a four-way product. Amnesiac can answer from its input alone. Gossip keeps the first assumption in scope for the second read. |
| [Binders](Binders.module) | Brood opens a function by supplying Err. Narcissus substitutes the whole function for its own argument. A constant body can hide the difference in the result while doubling the number of steps. |
| [Ledgers](Ledgers.module) | One repeated entry breaks agreement. Repeating the matching entry in the other book restores it. Repeating a different entry instead leaves equal totals and unequal bags. |
| [Mimics](Mimics.module) | Echo counts every list head twice. Diet and Food cooperate as shown above. The selector must also notice a change to an auxiliary judgment. |
| [Limits](Limits.module) | Mirror and Shadow separately introduce negative premises. Together they form a dependency cycle. Liar closes the cycle in one rule. Collapse gives a pair two competing projections. Quicksand asks for an unknown function from its value on one constant. |

## What is checked

* [The declaration audit](audit.metta) compares the original declaration
  bodies in order, ignoring only their origins, then checks the exact
  names of the zero, one or two extra inferences or rewrites. The alias
  control starts after the two constructor replacements. Its meaning is
  independently compared with Small, including the argument permutation.
* [The fixed questions](witnesses.metta) give an expected bag for every
  theory in a family. A row lists a call, the default answer bag and the
  exceptions. `()` is no answer. `(("Bag"))` is one answer containing
  no elements. Every unmentioned variant is a negative control for that row.
* [The selector test](selection.metta) checks which of four operations get
  native equations. Echo loses ordered choice. Diet, Food and Fed lose
  invocation. Once and Collapse keep their native equations. All the
  Mimics questions run again on the selected programs.
* [The compiler checks](limits.metta) require successful controls and exact
  refusals with their locations. Negative cycles go only to the Transform
  compiler. The projection conflict and higher-order pattern go to the
  equation translator. No timed-out run counts as an empty result.

## How small is small?

[Node](search.mjs) enumerates ground questions and checks the answers from
[MeTTa](search.metta). Size counts occurrences of constructors and variables
in all inputs. The judgment and the wrapper around a binder cost nothing.
The reported minimum is over the indicated finite fragment only.

| Family | Enumerated inputs | Questions |
| --- | --- | ---: |
| Choice | All terms of size up to 3 | 39 |
| Evaluation, Aliases | All terms of size up to 4 without Loop, in each spelling | 375 each |
| Movement | A, B, C and their binary pairs under Two, using leads, stuck, far and opens after Box | 48 |
| Scopes | A, B and their binary pairs under Pair, using copy, both, choice and leak | 24 |
| Binders | All closed terms through size 4, with both constants and every index bound in scope | 39 |
| Ledgers | A, B and their binary pairs under Pair, using agree, left and right | 18 |
| Mimics | Superpose or a call to Red or Blue, over all lists of up to two colours | 21 |
| Limits | Both bits for flip and back and every pair for same and other | 12 |

Bags compare up to order at every depth. In four questions a surrounding
Once or another Pickpocket can select either the colour or the bag holding
it. Each host must return one of the two allowed results. On every other
question the two hosts must agree exactly, multiplicity included.

# When one agent gives two answers

Two people can both act reasonably on their own messages and still make
incompatible decisions. These experiments separate four questions.

* How many different people authorized the answer?
* Is it still an answer to the current question?
* Has anyone already used the right to publish?
* Which call did the checking?

Run from the root of the CeTTa checkout.

```sh
./cetta --quiet --lang petta --profile extended tests/gslt/zoo/consensus/check.metta
```

The check compiles the chosen theory, enumerates reachable states and
requires a completed search. Each count includes the initial state.
Different histories reaching the same multiset give one state.

## Counting the same vote twice

[Delivery](Delivery.module) uses the vocabulary of
[Voting](../../../../examples/Voting.module). Alice, Bob and Carol each get
one ballot. Alice and Bob can each decide when they see two votes for a
colour. Either can look first. A clash records opposite decisions.

Two rules vary. The red route can deliver a second copy, and a recipient
can check or ignore the identity of the senders. Starting with three
unspent ballots and two pending decisions gives the following results.

| Delivery | Count distinct senders | Count messages |
| --- | --- | --- |
| Single copy | 69 states, safe | 69 states, safe |
| Red sent twice | 69 states, safe | 112 states, clash |

A shortest path to the clash takes six steps.

1. Alice votes red. The network delivers two copies.
2. Bob votes blue.
3. Carol votes blue.
4. Alice accepts red on her two receipts.
5. Bob accepts blue on two different signatures.
6. The clash rule sees both decisions.

All three voters are honest. The two middle protocols prevent this
failure for different reasons. The check replays the path under its
own rules and rejects it under each of the other three protocols and
the original voting language.

### The general calculation

Fix one decision slot and an electorate of size `n`. At most `f` senders
can endorse both colours. Identities are authentic. If one sender's
vote can arrive up to `k` times, then `r` messages guarantee only
`ceil(r/k)` senders. Counting distinct senders guarantees `r` directly.

Let the two guarantees be `a` and `b`, possibly different for each colour.
A split is possible exactly when both groups fit in the electorate and
`a + b ≤ n + f`. The two groups can then overlap entirely on senders
allowed to endorse both colours. The red retry case needs just one
red voter and two blue voters.

The Lean proofs are in Mettapedia under
`GSLT.Coordination.BallotDelivery`. See `split_iff` for the shortest
delivery count, `conflict_iff` for different retry limits, and
`Controls.threshold_square` for a second interaction. With five voters,
changing four signatures to three is safe if all voters are honest.
Allowing one equivocating voter is safe at four signatures. Together
these changes permit a split. The bound concerns one slot. Multi-round
agreement needs rules for carrying decisions between rounds.

## Two replies racing a correction

[Reply](Reply.module) starts with two workers, one outstanding correction
and one publication right. Starting a job captures the current revision.
A completed job may arrive after the correction. A publication records
both the revision read and the revision at publication.

| Publish rule | Correction rule | States | Stale publication | Two publications |
| --- | --- | ---: | --- | --- |
| Check revision | Retain spent right | 29 | No | No |
| Accept late | Retain spent right | 35 | Yes | No |
| Check revision | Reissue right | 31 | No | Yes |
| Accept late | Reissue right | 39 | Yes | Yes, even in one history with a stale reply |

For the third row, Alice reads and publishes at revision zero. An edit
restores the right. Bob reads and publishes at revision one. Both
checks pass. Which right was spent twice? The one attached to the
original obligation, which survives the edit.

`GSLT.Coordination.ReplySlot.safe_iff` proves both requirements for all
finite job batches and correction counts under this atomic publication
model. `per_revision` explains why a check confined to each revision
misses the bug. If both workers read before an edit, neither old answer
can publish under the safe policy. Progress requires another eligible
attempt. An external effect after publication needs its own delivery
and recovery policy.

## The question changes back

[Revision](Revision.module) reuses the room and the publication rule
of [Reply](Reply.module). The question can return to its original wording after an edit. Try two independent edits
to the rules.

* Allow a second correction that restores the original text.
* Accept an earlier draft whenever the text matches.

| Rules | No undo | Undo |
| --- | ---: | ---: |
| Require the same revision | 29 states, fresh | 69 states, fresh |
| Require the same text | 29 states, fresh | 77 states, stale |

Alice reads Red at revision 0. A correction changes it to Blue and
another restores Red. Alice can now publish the draft from revision 0
at revision 2. The check extracts that proof and replays it under all
four policies. Only the last accepts it. Every execution retains the
single publication right.

A pure answer determined entirely by the words still applies. Permission
to act on the earlier request may have expired. This is the ABA problem.
The owner needs a test that distinguishes all changes that matter for
the particular use of the answer.

`GSLT.Coordination.ReplySlot.Views.protects_iff` characterizes that test
for arbitrary views of a revision. For exact freshness with at most
`k` edits overall and at most `d` while a job remains eligible, `codes_iff`
gives the least number of labels for an equality test. It is
`min(d,k) + 1`. A cyclic counter of that size suffices. With fewer
labels, two revisions close enough for a single job to cross must share
a label. The owner has to enforce the edit bound independently. A short
counter alone cannot tell how often it has wrapped.

## Which call did the checking?

[Tickets](Tickets.module) starts with one desk for a question. When a
worker begins, the desk records the worker's name and the current
revision on a ticket. To publish, the ticket must still be current
and the right must be free. Vary two rules.

* May a new check replace the ticket while the first worker is busy?
* Can a different worker use that ticket?

Alice and Bob each have one request. The question can change once.

| Whose ticket works? | Wait for the desk | Allow replacement |
| --- | ---: | ---: |
| Same worker | 32 states, fresh | 54 states, fresh |
| Any worker | 32 states, fresh | 56 states, stale |

The shortest failure takes four moves.

1. Alice reads revision 0.
2. The question changes to revision 1.
3. Bob reads revision 1 and replaces the ticket.
4. Alice publishes her old answer. The desk checks Bob's ticket.

Now give both requests to Alice. With replacement, **both** rows
reach 53 states and both admit an old answer. A worker name cannot
distinguish two calls by the same worker.

There is also a way to get stuck without a single edit. Alice starts,
Bob replaces her ticket, then Bob withdraws. Alice has a current draft
and the right is free. The empty desk has no ticket to check. There
is only one state from here, counting the state itself.

In `Carried` the saved revision travels with the work. On return, one
step checks that revision and spends the right. With either assignment
of names there are 45 states, all fresh. After the withdrawal there
are three possibilities including the starting state. Alice can
withdraw too, or publish. This is a local progress result. Scheduling,
crashes and delivery to an external service are separate questions.

In Lean, `GSLT.Coordination.ReplySlot.Tickets.safe_iff` shows that for
all finite batches of distinct requests a single ticket is safe exactly
when checks are serialized or the publication labels distinguish
requests. `four_required` and `crossed` give the sharp length of the
failure. `Carried.project` maps every safe desk run to one with the
revision carried by each worker. `Carried.stranded` explains the extra
move that the desk loses.

## Further reading

* Malkhi and Reiter, [Byzantine quorum systems](https://users.ece.cmu.edu/~reiter/papers/1998/DC.pdf),
  on honest intersection and availability.
* Lamport, [Paxos Made Simple](https://lamport.azurewebsites.net/pubs/paxos-simple.pdf),
  on preserving earlier choices across proposal numbers.
* Herlihy and Wing, [Linearizability](https://www.cs.columbia.edu/~wing/publications/HerlihyWing90.pdf),
  on the instant at which a concurrent operation takes effect.
* Fischer, Lynch and Paterson, [Impossibility of Distributed Consensus with One Faulty Process](https://groups.csail.mit.edu/tds/papers/Lynch/jacm85.pdf),
  on the distinction between safety and guaranteed termination in a
  fully asynchronous system.
* Aghazadeh and Woelfel, [On the Time and Space Complexity of ABA Prevention and Detection](https://arxiv.org/abs/1507.02722),
  on the more general problem of detecting intervening writes with
  bounded shared objects.

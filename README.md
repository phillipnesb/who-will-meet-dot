# Who will meet Dot?

*When a message travels from hand to hand, can anyone promise that it arrives?*

Ann has a message for Dot. There is no phone network, so it can only travel when people meet: Ann hands a copy to Ben,
Ben meets Dot, Dot has it. Phones without a signal can pass messages on like this, and so do spacecraft.

Copies cost memory and battery, so a relay usually limits how many there may be. Then this is true:

> **A relay that limits its copies cannot promise delivery, unless it knows the meetings ahead.**

![Ann has a message for Dot and may have two copies about. She meets Ben and Cem. Ann and Ben have a copy, Cem has none. Then only Cem meets Dot, and the message does not arrive.](relay.svg)

## Why

Say there may be two copies. Ann meets Ben, then Cem. Now three people could be carrying the message, and there are only
two copies, so somebody has none. That somebody may be the only one who meets Dot.

It does not matter how clever the rule is. Ann may give both copies away, or keep one, or pick with care: someone is
always left without, and she cannot know whether it is the one who counts. With 8 copies it takes nine people who could
be carrying it, and with a thousand copies a thousand and one.

If Ann knows the meetings ahead, it is easy. She sees that Cem will meet Dot, gives Cem a copy, and one is enough.

## What is proved

[`Relay.lean`](Relay.lean) holds 24 theorems, checked by [Lean](https://lean-lang.org), a program that checks proofs step
by step. These are the ones that matter; the others are steps on the way.

| In words | In Lean |
|---|---|
| **With the timetable:** delivery can be promised exactly when a chain of meetings leads to Dot, and one copy is enough. | `promise_iff` |
| Where no such chain exists, nothing can deliver. | `nothing_beats_the_forecast` |
| **Without it:** whatever the rule, if it keeps to at most `L` copies, there is a timetable with a way through that it misses. `L + 2` people and `L + 1` meetings are enough. | `limited_copies_cannot_promise`, `no_promise_without_timetable` |
| **Throwing dice is no way out.** Let Ann meet `k` people. For some timetable, a rule that picks by chance delivers at most `L` times in `k + 1`. With 2 copies and 99 people met, that is 2 in 100. | `dice_do_not_help` |
| **Copying at every meeting always works**, if there is a way at all. | `copyAlways_misses_nobody` |
| And if nothing is known about the meetings, it is the only way that always works. | `only_way` |

So there is a choice of three: know the meetings, copy to everybody, or live with "probably".

## What it does not say

- **"Cannot promise" is not "does not work".** With enough people moving about, a few copies often get through. The
  theorem says that some timetable beats the rule, not that yours will.
- **"Knows the meetings" means all of them, and that they happen.** A late bus breaks the promise.
- It is a simple model: one message, meetings as single moments, no lost messages, full memories or flat batteries.
- The rule without a timetable is given more than a real one would have. It may remember every meeting so far, anyone's.
  Real relays know less, so the limit holds for them too.
- There is ground in between, which this does not cover: meetings that are likely, or sure to come round again.

## What was known before

The idea is not new, and we do not claim to be first.

- For **one copy**, Ramanathan, Basu and Krishnan showed it in 2007: with the schedule one copy is enough, without it no
  one-copy rule always works, and copying to everyone does
  ([paper](https://chants.cs.ucsb.edu/2007/papers/1-1.pdf), Lemmas 3.5 to 3.7).
- The **trick in the proof**, waiting to see who has a copy and then letting somebody else meet the addressee, is in
  Balasubramanian, Levine and Venkataramani's work on RAPID, also from 2007
  ([later version](https://people.cs.umass.edu/~arun/papers/RAPID-ToN.pdf), Theorem 1(a)). They limit how much fits
  through each meeting, with many messages; here the number of copies is limited, with one.
- **Relays with a fixed number of copies** are known as "spray and wait"
  ([Spyropoulos and others, 2008](https://doi.org/10.1109/TNET.2007.897964)).
- **Space networks** do plan ahead from a timetable, called a contact plan
  ([CCSDS 734.3-B-1](https://ccsds.org/Pubs/734x3b1.pdf)).

We did not find the statement for any number of copies, the one with dice, or a proof checked by a machine. Each is a
short step from the work above. If you know of an earlier one, please tell us and we will add it here.

## Check it yourself

With [Lean](https://lean-lang.org/install/) and Python installed:

    python check.py

It checks every theorem, and then that Lean refuses a false version. To see only the proof, run `lean Relay.lean` in this
folder: no output means that Lean found nothing wrong.

## Who made this

The question came from Phil. He had been thinking about a relay between phones, and saw that it could only guarantee
delivery if it could "determine ahead of time if a given device will receive a copy". Claude, an AI made by Anthropic,
wrote the proofs, the picture and this page. Lean checked the proofs. You need not trust either of us: run the check.

It grew out of [fair-flows](https://github.com/phillipnesb/fair-flows), where the relay itself is described.

It is free for everyone, for anything: [CC0](LICENSE), no permission or credit needed.

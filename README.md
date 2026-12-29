# Who will meet Dot?

*When a message travels from hand to hand, can anyone promise that it arrives?*

Phil asked the question. Claude, an AI made by Anthropic, wrote the proofs and this page. Lean, a program, checked the
proofs. If you find a mistake, or know who showed this earlier, please tell us: open an issue here.

Ann has a message for Dot. There is no phone network, so it can only travel when people meet: Ann hands a copy to Ben,
Ben meets Dot, Dot has it. Phones without a signal can pass messages on like this, and so do spacecraft.

Copies cost memory and battery, so some relays limit how many there may be. For them this is true:

> **A relay that limits its copies, and knows nothing of the meetings ahead, cannot promise delivery once there are two
> more people than copies. If it knows all the meetings, one copy is enough.**

To promise delivery means: whenever the meetings offer a way to Dot, the message gets to her.

![Ann has a message for Dot and may have two copies about. She meets Ben and Cem. Ann and Ben have a copy, Cem has none. Then only Cem meets Dot, and the message does not arrive.](relay.svg)

## Why

Say there may be two copies. Ann meets Ben, then Cem. Now three people could be carrying the message, and there are only
two copies, so somebody has none. That somebody may be the only one who meets Dot.

It does not matter how clever the rule is. Ann may give both copies away, or keep one, or pick with care: someone is
always left without, and she cannot know whether it is the one who counts. Nor does it matter whether copies are handed
back, or how the meetings went before, if they did not lead to Dot and more people could have a copy than there are
copies (`one_more_meeting_defeats_it`, in `Relay.lean`).

Two more people than copies is exactly where it begins, Ann and Dot included. With two copies and three people, say Ann,
Ben and Dot, both Ann and Ben can have one, so nobody who may meet Dot is left without. With two copies and four people,
as in the picture, every rule can fail.

If Ann knows the meetings ahead, it is easy. She sees that Cem will meet Dot, gives Cem a copy, and one is enough.

## What is proved

Five claims, all on one page, [`Challenge.lean`](Challenge.lean), and checked by [Lean](https://lean-lang.org), a program
that checks proofs step by step.

| In words | In Lean |
|---|---|
| **With the timetable** one copy is enough: it can be sure to arrive if a chain of meetings leads to Dot, and not otherwise. | `one_copy_is_enough` |
| **Without it**, take any rule that keeps to `L` copies, even one made for just this sender and this addressee. Among `L + 2` people or more, some timetable of `L + 1` meetings has a way through, and Dot never gets a copy. | `limited_copies_cannot_promise` |
| **That number is exact.** Among `L + 1` people or fewer, some rule with `L` copies, one at least, reaches everyone who can be reached. | `enough_for_a_small_group` |
| **Throwing dice** gives a chance, not a promise. Ann meets `k` people, then one of them, or Ann herself, meets Dot, however the dice fell. Even if all is known but who that will be, the best chance Ann can be sure of with `L ≤ k + 1` copies is `L` in `k + 1`, no more and no less. With 2 copies and 99 people met, that is 2 in 100. | `the_best_chance` |
| **Copying at every meeting** misses nobody, and a rule that never misses Dot must do the same until she can be reached. | `copying_is_the_only_sure_way` |

So once there are enough people, there is a choice of three: find out about the meetings, copy to everybody, or
live with "probably".

## What it does not say

- **"Cannot promise" is not "does not work".** With enough people moving about, a few copies often get through. The
  theorem says that some timetable beats the rule, not that yours will.
- **"Knows the meetings" means all of them, and that they happen.** A late bus breaks the promise.
- It is a simple model: one message, meetings as single moments, no lost messages, full memories or flat batteries.
- The rule without a timetable is given more than a real one would have. It may remember every meeting so far, anyone's.
  Real relays know less, so the limit holds for them too, and they may fail in a smaller group already.
- There is ground in between, which this does not cover: meetings that are likely, or sure to come round again. There one
  copy can be enough: if Ann is sure to see Dot again some day, she only has to keep the message until then. The dice are
  worked out only for Ann meeting everybody herself.

## What was known before

The idea is older than this page. We give a number only for a statement that we opened and read.

- For **one copy**, Ramanathan, Basu and Krishnan showed it in 2007
  ([paper](https://chants.cs.ucsb.edu/2007/papers/1-1.pdf)): without the schedule no one-copy rule always works
  (Lemma 3.5), copying to everyone does (Lemma 3.6), and with the schedule one copy is enough (Lemma 3.7).
- The **trick in the proof**, waiting to see who has a copy and then letting somebody else meet the addressee, is in
  Balasubramanian, Levine and Venkataramani's work on RAPID, also from 2007
  ([later version](https://people.cs.umass.edu/~arun/papers/RAPID-ToN.pdf), Theorem 1(a)), for many messages and meetings
  that carry little. It is for rules without dice, and does not limit the number of copies.
- **A relay with a fixed number of copies** is "spray and wait", by Spyropoulos, Psounis and Raghavendra (2005;
  [longer paper, 2008](https://doi.org/10.1109/TNET.2007.897964)). Section III-B of the longer one says, in words,
  that perhaps nobody with a copy ever sees the addressee.
- **Dice:** that the chance is no better than `L` in `k + 1` is the easy half of *Yao's principle* (1977): take the average
  over who meets Dot.
- **Space networks** do plan ahead from a timetable, called a contact plan
  ([CCSDS 734.3-B-1](https://ccsds.org/Pubs/734x3b1.pdf), Section 2.1).
- **The usual names:** copying at every meeting is *epidemic routing* (Vahdat and Becker, 2000). A chain of meetings in time
  order is a *journey* (Bui-Xuan, Ferreira and Jarry, 2003) or *time-respecting path* (Kempe, Kleinberg and Kumar, 2000).
  Jain, Fall and Patra (2004) studied routing with the meetings known. The counting is the *pigeonhole principle*. We have
  not opened these last three papers, nor Yao's, nor the one of 2005, so please correct us.

Claude searched, and we did not find the limit for any number of copies, the exact chance with dice, a proof that a sure
rule must copy at every meeting, or any of this checked by a machine. Nor did we find the exact number of people, but no
search was made for that by itself. Each is a short step from the work above, and somebody may well have taken it.

## Check it yourself

You need to read only [`Challenge.lean`](Challenge.lean): four definitions and the five claims. A machine does the rest.
With [Lean](https://lean-lang.org/install/) on Linux, in this folder:

    lake comparator --paranoid

This judge comes with Lean, and needs `bubblewrap` for a sandbox. It compares that page with [`Relay.lean`](Relay.lean),
lets Lean and five more checkers go through the 25 theorems there, and ends with `Your solution is okay!` Elsewhere,
`python check.py` is a simpler check, against mistakes and not against tricks. It also changes the numbers of people by
one, and sees that Lean then refuses.

## Who made this

The question came from Phil. He had been thinking about a relay between phones, and saw that it could only guarantee
delivery if it could "determine ahead of time if a given device will receive a copy". Claude wrote everything here:
the definitions and claims, the proofs, the check, the picture and this page. Lean checked the proofs, and for those you
need not trust either of us: run the check. No machine has checked that this page says what the claims say, or that we are
fair to earlier work. That is where a reader can help.

This is the second edition. The first left the number of people out of the sentence in bold, and its theorem could count
Ann herself as missed. Another Claude, asked to read it as a sceptic, found both.

It grew out of [fair-flows](https://github.com/phillipnesb/fair-flows), where the relay itself is described.

It is free for everyone, for anything: [CC0](LICENSE), no permission or credit needed.

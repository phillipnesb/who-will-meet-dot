/-! # Who will meet Dot? The proofs

The definitions and the five claims are those of the page `Challenge.lean`, word for word. A reader needs only that page:
everything else here is steps on the way. Lean 4.14.0 or 4.36.0, with no library, no `sorry` and no axiom of choice. -/

namespace Relay

/-- A timetable: the meetings among some people, kept like a log, the newest first. `(u, v)` means that `u` can hand something
to `v` at that moment, so a two-way meeting is two entries. The people `P` can be anything; `Fin n` is exactly `n` people. -/
abbrev Timetable (P : Type) := List (P × P)

/-- A journey: a chain of meetings, in time order, that leads from `a` to `b`. -/
inductive Journey {P : Type} (a : P) : Timetable P → P → Prop
  | start : Journey a [] a
  | wait {s : Timetable P} {b : P} (m : P × P) : Journey a s b → Journey a (m :: s) b
  | hop {s : Timetable P} {u : P} (v : P) : Journey a s u → Journey a ((u, v) :: s) v

/-- A rule for passing on a message that `a` has. Who holds a copy may depend on all the meetings so far, anybody's, but not
on those still to come. A new holder must just have met an old one. Copies may be dropped at any time. Every entry of the
list is a copy. -/
structure Rule {P : Type} (a : P) where
  holders : Timetable P → List P
  start : ∀ w, w ∈ holders [] → w = a
  meet : ∀ u v s w, w ∈ holders ((u, v) :: s) → w ∈ holders s ∨ (w = v ∧ u ∈ holders s)

/-- Does `d` hold a copy at any moment of the timetable? -/
def Rule.reaches {P : Type} [DecidableEq P] {a : P} (R : Rule a) (d : P) : Timetable P → Bool
  | [] => d ∈ R.holders []
  | m :: s => d ∈ R.holders (m :: s) || R.reaches d s

section
variable {P : Type} {a b d u v : P} {s : Timetable P}

/-! ## A copy can only be where a journey leads -/

/-- At first only `a` can be reached, … -/
theorem journey_nil : Journey a [] b ↔ b = a :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .start⟩

/-- … and after one more meeting `(u, v)` so can `v`, if `u` could. -/
theorem journey_cons : Journey a ((u, v) :: s) b ↔ Journey a s b ∨ (b = v ∧ Journey a s u) :=
  ⟨fun h => by
    cases h with
    | wait _ h => exact .inl h
    | hop _ h => exact .inr ⟨rfl, h⟩,
  fun h => h.elim (.wait _) fun h => h.1 ▸ .hop v h.2⟩

/-- Whoever holds a copy could be reached. -/
theorem Rule.journey (R : Rule a) : ∀ {s : Timetable P} {b : P}, b ∈ R.holders s → Journey a s b
  | [], b, h => journey_nil.2 (R.start b h)
  | (u, v) :: s, b, h => journey_cons.2 ((R.meet u v s b h).imp R.journey (And.imp_right R.journey))

variable [DecidableEq P]

theorem Rule.reaches_cons (R : Rule a) {m : P × P} :
    R.reaches d (m :: s) ↔ d ∈ R.holders (m :: s) ∨ R.reaches d s := by
  simp [Rule.reaches]

theorem Rule.reaches_now (R : Rule a) : ∀ {s : Timetable P}, d ∈ R.holders s → R.reaches d s
  | [], h => decide_eq_true h
  | _ :: _, h => R.reaches_cons.2 (.inl h)

theorem Rule.journey_of_reaches (R : Rule a) : ∀ {s : Timetable P}, R.reaches d s → Journey a s d
  | [], h => R.journey (of_decide_eq_true h)
  | m :: _, h => (R.reaches_cons.1 h).elim R.journey fun h => .wait m (R.journey_of_reaches h)

/-- **The heart of it.** If `d` could not be reached before, only `u` can have brought it the message now, and only if `u`
had a copy. -/
theorem Rule.had_one (R : Rule a) (no : ¬ Journey a s d) (h : R.reaches d ((u, d) :: s)) : u ∈ R.holders s :=
  match R.reaches_cons.1 h with
  | .inl h => (R.meet u d s d h).elim (fun h => absurd (R.journey h) no) (·.2)
  | .inr h => absurd (R.journey_of_reaches h) no

/-! ## Claim 1: one copy -/

/-- One copy. At the moments that `plan` names, whoever has it hands it over, if it is he who meets somebody. -/
def carry (a : P) (plan : Timetable P → Bool) : Timetable P → P
  | [] => a
  | (u, v) :: s => if plan ((u, v) :: s) ∧ carry a plan s = u then v else carry a plan s

/-- The rule with one copy for each plan on a list. -/
def follow (a : P) (plans : List (Timetable P → Bool)) : Rule a where
  holders s := plans.map (carry a · s)
  start _ h := have ⟨_, _, e⟩ := List.mem_map.1 h; e.symm
  meet u v s w h := by
    have ⟨p, hp, e⟩ := List.mem_map.1 h
    simp only [carry] at e; split at e
    · next c => exact .inr ⟨e.symm, List.mem_map.2 ⟨p, hp, c.2⟩⟩
    · exact .inl (List.mem_map.2 ⟨p, hp, e⟩)

/-- Every journey is a plan for one copy: hand it over at each hop. What the plan says of later moments does not matter. -/
theorem plan_of (way : Journey a s b) : ∃ p : Timetable P → Bool,
    ∀ q, (∀ t, t.length ≤ s.length → q t = p t) → carry a q s = b := by
  induction way with
  | start => exact ⟨fun _ => false, fun _ _ => rfl⟩
  | @wait s b m _ ih =>
    have ⟨p, h⟩ := ih
    refine ⟨fun t => decide (t.length ≤ s.length) && p t, fun q hq => ?_⟩
    have e := h q fun t ht => by simp [hq t (Nat.le_succ_of_le ht), ht]
    simp [carry, hq (m :: s) (Nat.le_refl _), e, Nat.not_succ_le_self]
  | @hop s u v _ ih =>
    have ⟨p, h⟩ := ih
    refine ⟨fun t => decide (s.length < t.length) || p t, fun q hq => ?_⟩
    have e := h q fun t ht => by simp [hq t (Nat.le_succ_of_le ht), Nat.not_lt.2 ht]
    simp [carry, hq ((u, v) :: s) (Nat.le_refl _), e]

/-- **Claim 1.** With the timetable, one copy is enough. -/
theorem one_copy_is_enough {P : Type} [DecidableEq P] (a b : P) (s : Timetable P) :
    (∃ R : Rule a, (∀ t, (R.holders t).length ≤ 1) ∧ b ∈ R.holders s) ↔ Journey a s b :=
  ⟨fun ⟨R, _, h⟩ => R.journey h, fun way =>
    have ⟨p, h⟩ := plan_of way
    ⟨follow a [p], fun _ => Nat.le_refl 1, List.mem_singleton.2 (h p fun _ _ => rfl).symm⟩⟩

/-! ## Claim 2: limited copies -/

/-- The pigeonhole principle. For each thing, `H` names the person who gets it. If each of some different people gets `m` or
more, there are at least `m` times as many things as people. -/
theorem pigeonhole {m : Nat} : ∀ {l H : List P}, l.Nodup → (∀ u ∈ l, m ≤ H.count u) → m * l.length ≤ H.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, H, nd, all => by
    have ⟨hx, nd⟩ := List.nodup_cons.1 nd
    have rest := pigeonhole (H := H.filter fun z => ¬ (z == x)) nd fun u hu => by
      rw [List.count_filter (by simp; exact fun e => hx (e ▸ hu))]; exact all u (.tail _ hu)
    have mine := all x (.head _)
    have : H.length = H.count x + _ := List.length_eq_countP_add_countP (p := (· == x)) (l := H)
    rw [← List.countP_eq_length_filter] at rest
    rw [List.length_cons, Nat.mul_succ]; omega

/-- Fewer things than people: somebody has none. -/
theorem someone_has_none {l H : List P} (different : l.Nodup) (h : H.length < l.length) : ∃ u ∈ l, ¬ u ∈ H :=
  Decidable.byContradiction fun no => by
    have := pigeonhole (m := 1) (H := H) different fun u hu =>
      List.count_pos_iff.2 (Decidable.byContradiction fun c => no ⟨u, hu, c⟩)
    omega

/-- **After any timetable at all** that does not lead to `d`, two-way meetings included: if more people could have a copy
than there are copies, one more meeting defeats the rule. A journey leads to `d`, and `d` never holds a copy. -/
theorem one_more_meeting_defeats_it (R : Rule a) (no : ¬ Journey a s d) {l : List P} (different : l.Nodup)
    (could : ∀ u ∈ l, Journey a s u) (more : (R.holders s).length < l.length) :
    ∃ u ∈ l, Journey a ((u, d) :: s) d ∧ ¬ R.reaches d ((u, d) :: s) :=
  have ⟨u, hu, out⟩ := someone_has_none different more
  ⟨u, hu, .hop d (could u hu), fun h => out (R.had_one no h)⟩

omit [DecidableEq P] in
/-- Ann meets everybody on a list, one after another. Now a copy can be with her or with them, and with nobody else. -/
theorem ann_meets_them : ∀ {met : List P} {u : P}, Journey a (met.map (a, ·)) u ↔ u ∈ a :: met
  | [], u => by rw [List.map_nil, journey_nil, List.mem_singleton]
  | x :: met, u => by
    rw [List.map_cons, journey_cons, ann_meets_them, ann_meets_them]
    simp only [List.mem_cons, true_or, and_true]; exact or_right_comm.trans or_assoc

end

/-- A list of all `n` people, made one by one. -/
theorem everybody {n : Nat} : ∀ m, m ≤ n →
    ∃ l : List (Fin n), l.length = m ∧ l.Nodup ∧ ∀ x : Fin n, x ∈ l ↔ x.1 < m
  | 0, _ => ⟨[], rfl, .nil, fun _ => ⟨nofun, fun h => absurd h (Nat.not_lt_zero _)⟩⟩
  | m+1, h => by
    have ⟨l, size, nd, all⟩ := everybody m (Nat.le_of_succ_le h)
    refine ⟨⟨m, h⟩ :: l, by rw [List.length_cons, size],
      List.nodup_cons.2 ⟨fun c => Nat.lt_irrefl m ((all _).1 c), nd⟩, fun x => ?_⟩
    simp only [List.mem_cons, all, Fin.ext_iff]; constructor <;> intro h <;> omega

/-- With `L + 2` people about, there are `L` others beside `a` and `d`. -/
theorem others {n : Nat} {a d : Fin n} (different : a ≠ d) : ∀ L, L + 2 ≤ n →
    ∃ met : List (Fin n), met.length = L ∧ (d :: a :: met).Nodup
  | 0, _ => ⟨[], rfl, by simp [different.symm]⟩
  | L+1, h => by
    have ⟨met, size, nd⟩ := others different L (Nat.le_of_succ_le h)
    have ⟨_, hn, all, _⟩ := everybody n (Nat.le_refl n)
    have ⟨x, _, new⟩ := someone_has_none (H := d :: a :: met) all (by simp only [List.length_cons]; omega)
    refine ⟨x :: met, by rw [List.length_cons, size], ?_⟩
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd new ⊢
    exact ⟨⟨nd.1.1, Ne.symm new.1, nd.1.2⟩, ⟨Ne.symm new.2.1, nd.2.1⟩, new.2.2, nd.2.2⟩

/-- **Claim 2.** Without the timetable, limited copies cannot promise: let `a` meet `L` others, and then let somebody who has
none meet `d`. -/
theorem limited_copies_cannot_promise {n L : Nat} (people : L + 2 ≤ n) {a d : Fin n} (different : a ≠ d) (R : Rule a)
    (limit : ∀ s, (R.holders s).length ≤ L) :
    ∃ s, s.length = L + 1 ∧ Journey a s d ∧ ¬ R.reaches d s := by
  have ⟨met, size, nd⟩ := others different L people
  have ⟨out, nd⟩ := List.nodup_cons.1 nd
  have ⟨u, _, way, missed⟩ := one_more_meeting_defeats_it R (mt ann_meets_them.1 out) nd
    (fun _ => ann_meets_them.2) (by rw [List.length_cons, size]; exact Nat.lt_succ_of_le (limit _))
  exact ⟨_, by simp [size], way, missed⟩

section
variable {P : Type} [DecidableEq P] {a d u : P} {s : Timetable P}

/-! ## Claim 3: a small group -/

/-- Who has a copy if one is made at every meeting, the newest holder first. -/
def flood (a : P) : Timetable P → List P
  | [] => [a]
  | (u, v) :: s => let h := flood a s; if u ∈ h ∧ ¬ v ∈ h then v :: h else h

/-- Just those who can be reached, … -/
theorem mem_flood : ∀ {s : Timetable P} {w : P}, w ∈ flood a s ↔ Journey a s w
  | [], w => by rw [journey_nil]; exact List.mem_singleton
  | (u, v) :: s, w => by
    rw [journey_cons, ← mem_flood, ← mem_flood]; simp only [flood]; split
    · next c => simp [c.1, or_comm]
    · next c => exact ⟨.inl, fun h => h.elim id fun h => Decidable.byContradiction fun n => c ⟨h.2, h.1 ▸ n⟩⟩

/-- … and each of them once. -/
theorem flood_nodup : ∀ s : Timetable P, (flood a s).Nodup
  | [] => by simp [flood]
  | (u, v) :: s => by
    simp only [flood]; split
    · next c => exact List.nodup_cons.2 ⟨c.2, flood_nodup s⟩
    · exact flood_nodup s

/-- Copy at every meeting, but keep only the newest `L` copies. Among `L + 1` people this is a rule: nobody has to give up a
copy before the last of them gets one. -/
def thrifty (a : P) {L : Nat} (few : ∀ l : List P, l.Nodup → l.length ≤ L + 1) : Rule a where
  holders s := (flood a s).take L
  start _ h := List.mem_singleton.1 (List.mem_of_mem_take h)
  meet u v s w h := by
    simp only [flood] at h; split at h
    · next c =>
      have room := Nat.le_of_succ_le_succ (few _ (List.nodup_cons.2 ⟨c.2, flood_nodup s⟩))
      show w ∈ (flood a s).take L ∨ w = v ∧ u ∈ (flood a s).take L
      rw [List.take_of_length_le room]
      exact (List.mem_cons.1 (List.mem_of_mem_take h)).elim (fun e => .inr ⟨e, c.1⟩) .inl
    · exact .inl h

/-- Whoever can be reached has a copy at the moment when that is so for the first time. -/
theorem thrifty_misses_nobody {L : Nat} (few : ∀ l : List P, l.Nodup → l.length ≤ L + 2) :
    ∀ {s : Timetable P}, Journey a s d → (thrifty a few).reaches d s
  | [], h => decide_eq_true (journey_nil.1 h ▸ .head _ : d ∈ [a].take (L+1))
  | (u, v) :: s, h => (Rule.reaches_cons _).2 <| by
    by_cases old : d ∈ flood a s
    · exact .inr (thrifty_misses_nobody few (mem_flood.1 old))
    · have ⟨e, hu⟩ := (journey_cons.1 h).resolve_left (mt mem_flood.2 old)
      have : flood a ((u, v) :: s) = d :: flood a s := by simp [flood, mem_flood.2 hu, ← e, old]
      exact .inl (show d ∈ (flood a ((u, v) :: s)).take (L+1) from this ▸ .head _)

/-- **Claim 3.** That number is exact. -/
theorem enough_for_a_small_group {n L : Nat} (people : n ≤ L + 1) (one : 1 ≤ L) (a : Fin n) :
    ∃ R : Rule a, (∀ s, (R.holders s).length ≤ L) ∧ ∀ s d, Journey a s d → R.reaches d s :=
  have few (l : List (Fin n)) (h : l.Nodup) : l.length ≤ L + 1 := Nat.le_of_not_lt fun more =>
    have ⟨_, size, _, all⟩ := everybody n (Nat.le_refl n)
    have ⟨x, _, out⟩ := someone_has_none h (size.symm ▸ Nat.lt_of_le_of_lt people more)
    out ((all x).2 x.2)
  match L, one with
  | _+1, _ => ⟨thrifty a few, fun _ => List.length_take_le .., fun _ _ => thrifty_misses_nobody few⟩

/-! ## Claim 4: dice -/

/-- The plan for a copy that is meant for `u`: it goes to `u` or to `d`, and to nobody else. -/
def meantFor (d u : P) : Timetable P → Bool
  | [] => false
  | (_, v) :: _ => u = v ∨ d = v

/-- Ann meets everybody on a list, once. The copy that is meant for `u` is now with `u`, if `u` was on the list. -/
theorem it_gets_there : ∀ {met : List P}, (d :: a :: met).Nodup →
    carry a (meantFor d u) (met.map (a, ·)) = if u ∈ met then u else a
  | [], _ => by simp [carry]
  | x :: met, h => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    have ih : carry a (meantFor d u) (met.map (a, ·)) = _ := it_gets_there (by simp [h])
    simp only [List.map_cons, carry, meantFor, decide_eq_true_eq, ih, List.mem_cons]
    by_cases hu : u ∈ met <;> by_cases e : u = x <;> simp_all

/-- Deal copies to the people on a list, round and round like cards, `L` for each fall of the dice. These get one in fall
`j`. -/
def hand (l : List P) (L j : Nat) : List P :=
  (List.range L).filterMap fun i => l[(L * j + i) % l.length]?

/-- If there are copies enough, everybody on the list gets one in `m` of the `N` falls: after `l.length` copies it is the
same person's turn again. -/
theorem dealt {l : List P} {L m N : Nat} (hu : u ∈ l) (few : L ≤ l.length) (enough : m * l.length ≤ L * N) :
    m ≤ (List.range N).countP fun j => u ∈ hand l L j := by
  have ⟨t, ht, here⟩ := List.getElem_of_mem hu
  have turn : ∀ N, L * N ≤ t + l.length * (List.range N).countP fun j => u ∈ hand l L j := by
    intro N; induction N with
    | zero => exact Nat.zero_le _
    | succ N ih =>
      rw [List.range_succ, List.countP_append, List.countP_singleton, Nat.mul_succ]
      generalize (List.range N).countP _ = c at ih ⊢
      split
      · rw [Nat.mul_succ]; omega
      · next h =>
        refine Nat.le_of_not_lt fun lt => h (decide_eq_true (List.mem_filterMap.2
          ⟨t + l.length * c - L * N, List.mem_range.2 ?_, ?_⟩))
        · rw [Nat.add_zero] at lt; omega
        · rw [Nat.add_sub_cancel' ih, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
            List.getElem?_eq_getElem ht, here]
  refine Nat.le_of_not_lt fun lt => ?_
  have := Nat.mul_le_mul_left l.length lt
  have := turn N
  rw [Nat.mul_succ, Nat.mul_comm _ m] at *; omega

/-- All the copies, over all the ways the dice can fall, on one heap. If `d` could not be reached
before and `u` meets `d` next, that is enough in no more ways than `u` has copies there. -/
theorem heap (no : ¬ Journey a s d) {L : Nat} : ∀ dice : List (Rule a), (∀ R ∈ dice, (R.holders s).length ≤ L) →
    ∃ H : List P, H.length ≤ L * dice.length ∧ ∀ u, dice.countP (·.reaches d ((u, d) :: s)) ≤ H.count u
  | [], _ => ⟨[], Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | R :: dice, limit => by
    have ⟨H, size, count⟩ := heap no dice fun R h => limit R (.tail _ h)
    refine ⟨R.holders s ++ H, ?_, fun u => ?_⟩
    · have := limit R (.head _)
      rw [List.length_append, List.length_cons, Nat.mul_succ]; omega
    · have := count u
      rw [List.countP_cons, List.count_append]; split
      · next h => have := List.count_pos_iff.2 (R.had_one no h); omega
      · omega

/-- **Claim 4.** With dice, the best chance is `L` in `k + 1`: no more, by the pigeonhole principle, and no less, by dealing
the copies out in turn. -/
theorem the_best_chance {P : Type} [DecidableEq P] {a d : P} (met : List P) (different : (d :: a :: met).Nodup) {L : Nat}
    (few : L ≤ met.length + 1) (m N : Nat) :
    (∃ dice : List (Rule a), dice.length = N ∧ (∀ R ∈ dice, ∀ s, (R.holders s).length ≤ L) ∧
      ∀ u ∈ a :: met, m ≤ dice.countP (·.reaches d ((u, d) :: met.map (a, ·)))) ↔
    m * (met.length + 1) ≤ L * N := by
  constructor
  · intro ⟨dice, size, limit, all⟩
    have ⟨out, nd⟩ := List.nodup_cons.1 different
    have ⟨H, total, count⟩ := heap (mt ann_meets_them.1 out) dice fun R h => limit R h (met.map (a, ·))
    exact size ▸ Nat.le_trans (pigeonhole nd fun u hu => Nat.le_trans (all u hu) (count u)) total
  · intro enough
    refine ⟨(List.range N).map fun j => follow a ((hand (a :: met) L j).map (meantFor d)), by simp,
      fun R h s => ?_, fun u hu => ?_⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
      simpa [follow, hand] using
        List.length_filterMap_le (fun i => (a :: met)[(L * j + i) % (a :: met).length]?) (List.range L)
    · have carried : carry a (meantFor d u) (met.map (a, ·)) = u := by
        rw [it_gets_there different]; split
        · rfl
        · next c => exact ((List.mem_cons.1 hu).resolve_right c).symm
      rw [List.countP_map]
      refine Nat.le_trans (dealt hu few enough) (List.countP_mono_left fun j _ hj => Rule.reaches_now _ ?_)
      exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨u, of_decide_eq_true hj, rfl⟩, by simp [carry, meantFor, carried]⟩

/-! ## Claim 5: copying -/

/-- **Claim 5.** Until `d` can be reached, copying at every meeting is the only sure way: if
somebody who could have a copy has none, that may be who meets `d` next. -/
theorem copying_is_the_only_sure_way {P : Type} [DecidableEq P] (a : P) :
    (∃ R : Rule a, ∀ s u, u ∈ R.holders s ↔ Journey a s u) ∧
    ∀ (R : Rule a) (d : P), (∀ s, Journey a s d → R.reaches d s) →
      ∀ s u, ¬ Journey a s d → (u ∈ R.holders s ↔ Journey a s u) := by
  refine ⟨⟨⟨flood a, fun _ => List.mem_singleton.1, fun u v s w h => ?_⟩, fun _ _ => mem_flood⟩,
    fun R d never s u no => ?_⟩
  · simpa only [mem_flood, journey_cons] using h
  · exact ⟨R.journey, fun way => R.had_one no (never _ (.hop d way))⟩

end

end Relay

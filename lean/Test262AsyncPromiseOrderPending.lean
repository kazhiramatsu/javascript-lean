import Test262AsyncPromiseOrderHistory

/-!
A verified pending slot belongs to a retained, unexecuted listener on a settled race. Pending source and derived capability remain paired. All delivered listeners have an actual reaction record and both settlements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseOrder
open PromiseMethod (Tag)
open Async (Outcome)

theorem every {p : α → Bool} {xs : List α} (ok : xs.all p = true) :
    ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => exact fun _ h => nomatch h
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro a h
    cases h with
    | head => exact ok.1
    | tail _ h => exact ih ok.2 _ h

theorem exists_of_any {p : α → Bool} {xs : List α} (ok : xs.any p = true) :
    ∃ x ∈ xs, p x = true := by
  induction xs with
  | nil => cases ok
  | cons x xs ih =>
    rw [List.any_cons,Bool.or_eq_true] at ok
    rcases ok with first | later
    · exact ⟨x,.head _,first⟩
    · obtain ⟨v,h,hit⟩ := ih later
      exact ⟨v,.tail _ h,hit⟩

theorem negative {b : Bool} (ok : (!b) = true) : b = false := by
  cases b with
  | true => cases ok
  | false => rfl

theorem tag_eq {l : Listener} {k : Tag} (ok : kind l k = true) : l.tag = k := by
  cases k with
  | reaction cap label =>
    cases label with
    | cleanup _ => cases ok
    | thenPair yes no =>
      cases yes <;> cases no <;> try cases ok
      have eq : l.cap = cap := beq_iff_eq.mp ok
      rw [Listener.tag,eq]
  | assimilate | forward | restore => cases ok

def State.Loser (s : State) (l : Listener) : Prop :=
  ∃ g i ks r, l.route = .element g i ∧ g.op = .race ∧
    expected g (s.rows g) = some r ∧ s.world.tasks.lookup g.cap.dest = some (.settled r) ∧
    s.world.tasks.lookup l.source = some (.pending ks) ∧ l.tag ∈ ks ∧
    s.world.tasks.lookup l.cap.dest = some (.pending []) ∧
    s.entries.any (fun e => e.listener.cap == l.cap) = false

def State.Delivered (s : State) (l : Listener) : Prop :=
  ∃ r out e, s.world.tasks.lookup l.source = some (.settled r) ∧
    s.world.tasks.lookup l.cap.dest = some (.settled out) ∧
    e ∈ s.entries ∧ e.listener.cap = l.cap ∧ e.arg = r

theorem delivered_ok {s : State} {l : Listener} (ok : delivered s l = true) :
    s.Delivered l := by
  unfold delivered at ok
  cases a : s.world.tasks.lookup l.source with
  | none => rw [a] at ok; cases ok
  | some p =>
    rw [a] at ok
    cases p with
    | pending => cases ok
    | settled r =>
      cases b : s.world.tasks.lookup l.cap.dest with
      | none => rw [b] at ok; cases ok
      | some q =>
        rw [b] at ok
        cases q with
        | pending => cases ok
        | settled out =>
          obtain ⟨e,hit,matchArg⟩ := exists_of_any ok
          obtain ⟨token,arg⟩ := Bool.and_eq_true_iff.mp matchArg
          exact ⟨r,out,e,a,b,hit,beq_iff_eq.mp token,beq_iff_eq.mp arg⟩

theorem waiting_ok {s : State} {l : Listener} (ok : waiting s l = true) :
    s.Loser l := by
  unfold waiting at ok
  cases route : l.route with
  | client => rw [route] at ok; cases ok
  | element g i =>
    rw [route] at ok
    cases a : s.world.tasks.lookup l.source with
    | none => rw [a] at ok; cases ok
    | some p =>
      rw [a] at ok
      cases p with
      | settled _ => cases ok
      | pending ks =>
        cases b : s.world.tasks.lookup l.cap.dest with
        | none => rw [b] at ok; cases ok
        | some p =>
          rw [b] at ok
          cases p with
          | settled _ => cases ok
          | pending rest =>
            cases rest with
            | cons _ _ => cases ok
            | nil =>
              obtain ⟨both,no⟩ := Bool.and_eq_true_iff.mp ok
              obtain ⟨both,subscribed⟩ := Bool.and_eq_true_iff.mp both
              obtain ⟨race,win⟩ := Bool.and_eq_true_iff.mp both
              obtain ⟨k,hit,eq⟩ := exists_of_any subscribed
              obtain ⟨r,goal,settlement⟩ := (agrees_iff s g).mp win
              exact ⟨g,i,ks,r,route,beq_iff_eq.mp race,goal,settlement,a,by
                rw [tag_eq eq]; exact hit,b,negative no⟩

theorem pending_only {s : State} {i : Nat} {ks : List Tag}
    (ok : allowed s i = true) (pending : s.world.tasks.lookup i = some (.pending ks)) :
    ∃ l ∈ s.listeners, (i = l.source ∨ i = l.cap.dest) ∧ s.Loser l := by
  rw [allowed,pending] at ok
  obtain ⟨l,hit,found⟩ := exists_of_any ok
  obtain ⟨which,valid⟩ := Bool.and_eq_true_iff.mp found
  refine ⟨l,hit,?_,waiting_ok valid⟩
  rw [Bool.or_eq_true] at which
  rcases which with source | derived
  · exact .inl (Nat.eq_of_beq_eq_true source)
  · exact .inr (Nat.eq_of_beq_eq_true derived)

end JsProof.Test262.AsyncPromiseOrder

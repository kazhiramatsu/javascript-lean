import Test262AsyncPromiseInputsAccept

/-!
An empty race and both its dependent promises still have their original subscriber lists. No other pending slot or delivered listener from that chain is tolerated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInputs
open AsyncPromiseOrder (State Entry every empty_of)
open PromiseMethod (Pair Tag)

variable {s : State} {id : Nat} {child : Pair}

theorem resultAt_iff {r : Async.Outcome} : resultAt s id = some r ↔
    s.world.tasks.lookup id = some (.settled r) := by
  unfold resultAt
  cases found : s.world.tasks.lookup id with
  | none => constructor <;> intro h <;> cases h
  | some slot =>
    cases slot with
    | pending => constructor <;> intro h <;> cases h
    | settled => constructor <;> intro h <;> cases h <;> rfl

theorem slot_settled (ok : (resultAt s id).isSome = true) :
    ∃ r, s.world.tasks.lookup id = some (.settled r) := by
  cases res : resultAt s id with
  | none => rw [res] at ok; cases ok
  | some r => exact ⟨r,resultAt_iff.mp res⟩

theorem waiting_ok (ok : waiting s id child = true) :
    s.world.tasks.lookup id = some (.pending [tag child]) := by
  unfold waiting at ok
  cases found : s.world.tasks.lookup id with
  | none => rw [found] at ok; cases ok
  | some slot =>
    rw [found] at ok
    cases slot with
    | settled => cases ok
    | pending subscribers =>
      cases subscribers with
      | nil => cases ok
      | cons k rest =>
        cases rest with
        | cons => cases ok
        | nil =>
          change tagged child k = true at ok
          cases k with
          | reaction cap link =>
            cases link with
            | cleanup => cases ok
            | thenPair yes no =>
              cases yes <;> cases no <;> try cases ok
              have eq : cap = child := of_decide_eq_true ok
              rw [eq]
              rfl
          | _ => cases ok

theorem leaf_ok (ok : leaf s id = true) :
    s.world.tasks.lookup id = some (.pending []) := by
  unfold leaf at ok
  cases found : s.world.tasks.lookup id with
  | none => rw [found] at ok; cases ok
  | some slot =>
    rw [found] at ok
    cases slot with
    | settled => cases ok
    | pending subscribers =>
      cases subscribers with
      | cons => cases ok
      | nil => rfl

structure Dormant (c : Context) (s : State) : Prop where
  empty : ∃ identity g, c.origin = .array identity g ∧ g.op = .race ∧ g.count = 0 ∧ s.rows g = []
  root : s.world.tasks.lookup c.origin.cap.dest = some (.pending [tag c.watcher])
  watcher : s.world.tasks.lookup c.watcher.dest = some (.pending [tag c.child])
  child : s.world.tasks.lookup c.child.dest = some (.pending [])
  others : ∀ i ∈ List.range s.world.tasks.fresh, related c i = false →
    ∃ r, s.world.tasks.lookup i = some (.settled r)
  skipped : ∀ e ∈ s.entries, related c e.listener.cap.dest = false

theorem pending_ok {c : Context} (ok : pending c s = true) : Dormant c s := by
  unfold pending at ok
  obtain ⟨ok,skipped⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,others⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,child⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,watcher⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨empty,primary⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_,waiting_ok primary,waiting_ok watcher,leaf_ok child,?_,
    fun e member => AsyncPromiseOrder.negative (every skipped _ member)⟩
  · cases shape : c.origin with
    | abrupt => rw [shape] at empty; cases empty
    | array identity g =>
      rw [shape,noInput] at empty
      obtain ⟨first,rows⟩ := Bool.and_eq_true_iff.mp empty
      obtain ⟨op,size⟩ := Bool.and_eq_true_iff.mp first
      exact ⟨identity,g,rfl,beq_iff_eq.mp op,Nat.eq_of_beq_eq_true size,empty_of rows⟩
  · intro i valid other
    have slot := every others i valid
    change (related c i || (resultAt s i).isSome) = true at slot
    rw [other] at slot
    exact slot_settled slot

end JsProof.Test262.AsyncPromiseInputs

import Test262AsyncSumDriver

/-!
The common FIFO scheduler must consume exactly three jobs, independent of the supported numeric operands. Incorrect expectations still execute all three jobs and preserve the original fulfillment, with one unhandled child rejection and no completion callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSum
open JsProof.Values (Number Datum Text)
open AsyncEdge (Driver Op Execution)
open GeneratorMeta (V key flag str ascii)

variable {p : Program} {z : Number}

def agrees (p : Program) (z : Number) := (value z).same (value p.expect)

theorem agrees_iff : agrees p z = true ↔ z = p.expect := by
  rw [agrees,Async.Value.same_iff]
  exact ⟨fun e => Datum.number.inj (Async.Value.scalar.inj e),fun e => congrArg value e⟩

theorem left (p : Program) : (driver p).engine.handle (AsyncEdge.pop (issued p))
    (.first,normal p.a) = some (held p) := rfl

theorem right (result : sum p.a p.b = some z) : (driver p).engine.handle
    (AsyncEdge.pop (held p)) (.second p.a,normal p.b) = some (done p z) := by
  have action : resume p 4 {} (.second p.a,normal p.b) =
      some ({},[.settle Slot.result.number (normal z)]) := by
    unfold normal value
    rw [resume,result]
    rfl
  change AsyncEdge.send _ (resume p 4 {} (.second p.a,normal p.b)) = _
  rw [action]
  rfl

theorem callback (p : Program) (z : Number) : (driver p).engine.handle
    (AsyncEdge.pop (done p z)) (.report,normal z) = some (ended p z (agrees p z)) := by
  change AsyncEdge.send (AsyncEdge.pop (done p z)).tasks
    (some (record {} (agrees p z),[AsyncEdge.Op.settle Slot.chainedResult.number (finish (agrees p z))])) = _
  cases agrees p z <;> rfl

theorem order (result : sum p.a p.b = some z) :
    Reactions.Runs (driver p).engine (issued p) (history p z) (ended p z (agrees p z)) :=
  .next (js := []) rfl (left p)
    (.next (js := []) rfl (right result)
      (.next (js := []) rfl (callback p z) (.idle rfl)))

theorem timed (result : sum p.a p.b = some z) (fuel : Nat) :
    (driver p).run fuel = some (ended p z (agrees p z)) ↔ 3 ≤ fuel := by
  unfold AsyncEdge.Driver.run
  rw [start]
  dsimp only [Bind.bind,Option.bind]
  constructor
  · intro got
    exact ((order result).budget fuel).mp ⟨_,got⟩
  · intro h
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (order result).replay extra

theorem accepted (result : sum p.a p.b = some p.expect) :
    Execution (driver p) (issued p) (history p p.expect) (ended p p.expect true) := by
  have trace := order result
  rw [agrees_iff.mpr rfl] at trace
  exact ⟨start p,trace,rfl,rfl⟩

theorem rejected (result : sum p.a p.b = some z) (different : z ≠ p.expect) :
    (driver p).run 3 = some (ended p z false) ∧
    (ended p z false).data.callbacks = [] ∧
    (ended p z false).tasks.unhandled = [2] ∧
    (ended p z false).tasks.lookup 0 = some (.settled (normal z)) ∧
    (ended p z false).tasks.lookup 2 = some (.settled raise) ∧
    ¬ (driver p).Passes := by
  have no : agrees p z = false := by
    cases b : agrees p z with
    | false => rfl
    | true => exact False.elim (different (agrees_iff.mp b))
  have step := (timed result 3).mpr (Nat.le_refl _)
  rw [no] at step
  exact ⟨step,rfl,rfl,rfl,rfl,AsyncEdge.Driver.refute step (fun h => by cases h.2)⟩

def approved (p : Program) := decide (sum p.a p.b = some p.expect)

def Runs (p : Program) : Prop :=
  (∀ strict, Setup strict) ∧ ∃ z, sum p.a p.b = some z ∧ (driver p).Passes

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,decide_eq_true_eq]
  constructor
  · intro ok
    exact ⟨setup,p.expect,ok,_,_,_,accepted ok⟩
  · rintro ⟨_,z,got,ok⟩
    by_cases yes : z = p.expect
    · rw [← yes]; exact got
    · exact False.elim ((rejected got yes).2.2.2.2.2 ok)

theorem unique (ok : Runs p) {s jobs t} (run : Execution (driver p) s jobs t) :
    s = issued p ∧ jobs = history p p.expect ∧ t = ended p p.expect true :=
  run.deterministic (accepted (of_decide_eq_true (approved_iff.mpr ok)))

end JsProof.Test262.AsyncSum

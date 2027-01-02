import FlowJumpGroupBody

/-!
Push labels in source order, then discharge them on return. For a
loop, an exact number of VM head dispatches must fit the given budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpGroupComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open Values (Number Text)
open JumpGroup (Atom Act Inner Numeric Job Form Command successor)
variable {x y : Work} {a b : Act} {ls : List String} {s t : World}
  {r : TryFlow.Result Atom} {n fuel : Nat} {target : String} {msg : Text}
  {c : Command} {p q : JumpGroup.Program}

variable {item : Iteration} {action : JumpGroup.Item}
  {loop : List String → Actions World Atom} {original : List String → TryLoop.Loop World Atom}

def wrap : List String → Iteration → Iteration
  | [],item => item
  | name::names,item => JumpRoute.label name (wrap names item)

theorem wrap_eq (ok : ∀ ls, Implements (item ls) (action ls)) (names extra) :
    Implements (wrap names item extra) (JumpGroup.wrap names action extra) := by
  induction names generalizing extra with
  | nil => exact ok extra
  | cons name names ih => exact JumpRoute.label_eq ih name extra

theorem wrap_iff {extra} :
    Trace (wrap ls item extra) s r t ↔
      ∃ e, Trace (item (extra ++ ls)) s e t ∧ JumpGroup.finish ls e = r := by
  induction ls generalizing extra r with
  | nil =>
    rw [wrap,List.append_nil]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨e,h,eq⟩ => by rw [JumpGroup.finish] at eq; cases eq;exact h⟩
  | cons name names ih =>
    rw [wrap,JumpRoute.label_iff]
    constructor
    · rintro ⟨u,first,last⟩
      obtain ⟨e,path,eq⟩ := ih.mp first
      rw [List.append_assoc,List.singleton_append] at path
      exact ⟨e,path,by rw [JumpGroup.finish,eq];exact TryFlow.closeLabel_iff.mpr last⟩
    · rintro ⟨e,path,rfl⟩
      refine ⟨_,ih.mpr ⟨e,?_,rfl⟩,TryFlow.closeLabel_iff.mp rfl⟩
      rw [List.append_assoc,List.singleton_append]
      exact path

def drive (loop : List String → Actions World Atom) (pre : Bool) (fuel : Nat) : Iteration :=
  fun labels => pump (loop labels) fuel pre .undef

theorem drive_eq (ok : ∀ ls, Models (loop ls) (original ls)) (pre fuel labels) :
    Implements (drive loop pre fuel labels) (JumpGroup.drive original pre fuel labels) :=
  pump_eq (ok labels) fuel pre .undef

theorem drive_iff {pre} :
    Trace (wrap ls (drive loop pre fuel) []) s r t ↔
      ∃ e n, n ≤ fuel ∧ Execution (loop ls) n pre .undef s (e,t) ∧ JumpGroup.finish ls e = r := by
  rw [wrap_iff,List.nil_append]
  constructor
  · rintro ⟨e,path,done⟩
    obtain ⟨n,le,ran⟩ := TryLoopComposition.pump_iff.mp path
    exact ⟨e,n,le,ran,done⟩
  · rintro ⟨e,n,le,ran,done⟩
    exact ⟨e,TryLoopComposition.pump_iff.mpr ⟨_,le,ran⟩,done⟩

end JsProof.Test262.JumpGroupComposition

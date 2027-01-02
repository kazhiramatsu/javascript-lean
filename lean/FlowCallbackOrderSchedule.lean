import FlowAnnexEvalCells
import FlowClassSortMethods
import FlowClassSortRun
import FlowLinearGuard
import FlowLinearSnapshot
import Test262CallbackOrder

/-!
The implementation chooses the pairs and may repeat them. Every call
enters a fresh comparison frame. The sign agrees with the descending
key in either direction and the comparator leaves its entire caller
state untouched. The stable sort schedule runs on the same key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallbackOrderComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object ObjectId)
open Objects
open GeneratorMeta (V key num)
open Values (Number Text)
open SortScripts (Realm)
open CallbackOrder (Setup Sign Schedule Admitted Correct Wrote elements slots descending
  base callback method dispatch)
variable {A B : Type} {strict : Bool} {h t u : Realm} {s : Setup}
  {xs ys : List Nat} {p : CallbackOrder.Program}

def compareIn (f : FunctionReturn.Frame) : Code A Sign :=
  fetch (f.get "x") fun
    | .primitive (.number x) => fetch (f.get "y") fun
      | .primitive (.number y) => fetch (CallbackOrder.branch x y) .done
      | _ => .blocked "missing second numeric argument"
    | _ => .blocked "missing first numeric argument"

theorem compareIn_eq (f : FunctionReturn.Frame) (a : A) :
    effect (compareIn f) a = (CallbackOrder.body f).map fun r => (r,a) := by
  rw [compareIn,Flow.Linear.lookup,CallbackOrder.body]
  cases f.get "x" with
  | none => rfl
  | some x =>
    cases x with
    | primitive x =>
      cases x <;> try rfl
      rename_i first
      dsimp only [Bind.bind,Option.bind]
      rw [Flow.Linear.lookup]
      cases f.get "y" with
      | none => rfl
      | some y =>
        cases y with
        | primitive y =>
          cases y <;> try rfl
          rename_i last
          dsimp only [Bind.bind,Option.bind]
          cases CallbackOrder.branch first last <;> rfl
        | _ => rfl
    | _ => rfl

def schedule (strict : Bool) : Schedule → Code A (List Sign)
  | [] => .done []
  | (x,y)::tail =>
    (compareIn (FunctionReturn.enter strict ["x","y"] [x.value,y.value])).bind fun sign =>
    (schedule strict tail).bind fun more => .done (sign::more)

theorem schedule_eq (strict pairs) (a : A) :
    effect (schedule strict pairs) a = CallbackOrder.execute strict a pairs := by
  induction pairs with
  | nil => rfl
  | cons item tail ih =>
    obtain ⟨x,y⟩ := item
    rw [schedule,sequence,compareIn_eq,CallbackOrder.execute,CallbackOrder.compare]
    cases CallbackOrder.body (FunctionReturn.enter strict ["x","y"] [x.value,y.value]) with
    | none => rfl
    | some =>
      dsimp only [Bind.bind,Option.bind,Option.map]
      rw [sequence,ih]
      cases CallbackOrder.execute strict a tail <;> rfl

theorem admitted {items entries pairs}
    (keyed : ArraySort.decorate descending 0 items = some entries)
    (allowed : Admitted entries pairs) (strict : Bool) (a : A) :
    ∃ signs, Trace (schedule strict pairs) a signs a ∧
      Correct pairs signs ∧ signs.length = pairs.length := by
  obtain ⟨signs,run,rest⟩ := CallbackOrder.consistent keyed allowed strict a
  exact ⟨signs,trace_iff.mpr ((schedule_eq ..).trans run),rest⟩

end JsProof.Test262.CallbackOrderComposition

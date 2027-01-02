import FlowCallbackOrderRealm

/-!
Run each range operation with the sorting context of the issued ticket.
Preparation uses its callable check. The collection yields the actual
snapshot for the stable arrangement. Writes and deletes are committed
on the final scan heap, which can contain effects of property accesses.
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
open Flow.Linear.Gate (receiving)
open SearchEffects.HookFlow (load load_effect)

open Flow.SortSchedule (prepare scan arrange)
open Flow.RangeSchedule (walk)

abbrev methods := SortScripts.SortFlow.methods []

theorem models (s : Setup) :
    Flow.RangeSchedule.Models machine methods s.ops.range :=
  SortScripts.SortFlow.models [] NumberText.render

def commit (plan : ArraySort.Plan) (values : List V) : Code Realm Unit :=
  (walk methods (ArraySort.script plan values)).bind fun
    | .normal () => .done ()
    | _ => .blocked "abrupt sort commit"

theorem commit_eq (s : Setup) (plan values h) :
    store (commit plan values) h = (do
      let (.normal (),u) ← ArrayRange.perform s.ops.range h (ArraySort.script plan values) | none
      pure u) := by
  rw [commit,store_bind,effect_of_implements (Flow.RangeSchedule.walk_iff (models s) _)]
  apply continue_eq; rintro ⟨result,u⟩;cases result <;> rfl

def mutate (s : Setup) (xs ys : List Nat) : Code Realm Unit :=
  (prepare methods s.ops s.request).bind fun
    | .normal plan => (scan methods plan 0 [] xs.length).bind fun
      | .normal values => require (values = elements xs) <|
        (arrange descending values).bind fun ordered =>
          require (ordered = elements ys) <| commit plan ordered
      | _ => .blocked "abrupt sort scan"
    | _ => .blocked "abrupt sort preparation"

theorem mutate_eq (s xs ys) :
    store (mutate s xs ys) s.heap = CallbackOrder.mutate s xs ys := by
  rw [mutate,store_bind,effect_of_implements
    (Flow.SortSchedule.prepare_iff (ops := s.ops) (models s) _),CallbackOrder.mutate]
  apply continue_eq; rintro ⟨r,h⟩
  rcases r with plan|_|_ <;> try rfl
  dsimp only
  rw [store_bind,effect_of_implements
    (Flow.SortSchedule.scan_iff (ops := s.ops) (models s) _ _ _ _)]
  apply continue_eq;rintro ⟨r,t⟩
  rcases r with values|_|_ <;> try rfl
  dsimp only
  rw [store_require]
  apply continue_eq;intro _
  rw [store_bind,show effect (arrange descending values) t = _ from
    Flow.SortSchedule.arranged t descending values]
  cases ArraySort.sorted descending values with
  | none => rfl
  | some ordered =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_require]
    apply continue_eq;intro _
    exact commit_eq s ..

theorem mutate_iff :
    Trace (mutate s xs ys) s.heap () u ↔ Wrote s xs ys u := by
  rw [Trace,store_trace,mutate_eq,CallbackOrder.mutate_iff]

theorem ordered (ok : Trace (mutate s xs ys) s.heap () u) (strict : Bool) :
    ArraySort.invoke s.ops s.heap s.request xs.length = some (.normal (.object s.array),u) ∧
    CallbackOrder.Guaranteed strict (elements xs) (elements ys) :=
  ⟨(mutate_iff.mp ok).invoke,(mutate_iff.mp ok).result strict⟩

end JsProof.Test262.CallbackOrderComposition

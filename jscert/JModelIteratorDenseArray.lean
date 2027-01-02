import JModelIteratorDenseLiteral
import JModelIteratorConsumerBoundary
import Test262IteratorLazyMethods

/-!
Install the dense array in the current heap. The cursor runs in an isolated copy, so the emitted result objects cannot consume addresses in the enclosing program.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorDense
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open Iteration.Indexed (plain Collected collect)
open IteratorPlan (Apply)
open IteratorPass (layout)
open IteratorTrace (arrayProto)
open Flow.Linear (isolate isolate_trace)
variable {u : Memory} {xs ys : List V} {actions : List Apply}
def select (xs : List V) : Code Memory Unit :=
  fetch (Arrays.literal (some arrayProto) (xs.map some)) fun o =>
    (FromClient.allocate o).bind fun i => .read fun t =>
      (isolate (Iteration.Indexed.start t i .value) (walk layout xs)).bind fun _ => .done ()

theorem select_iff : Ends (select xs) h () t ↔ IteratorLazy.Selected h xs t := by
  constructor
  · intro ran
    rw [select] at ran
    cases lit : Arrays.literal (some arrayProto) (xs.map some) with
    | none => rw [lit] at ran; cases relation.mp ran
    | some o =>
      rw [lit] at ran
      obtain ⟨i,u,made,rest⟩ := AsyncMachine.bind.mp ran
      rw [relation,Flow.Runs.read_iff,← relation,AsyncMachine.bind] at rest
      obtain ⟨⟨⟨⟩,z⟩,_,seen,last⟩ := rest
      obtain ⟨stepped,rfl⟩ := isolate_trace.mp seen
      cases relation.mp last
      exact ⟨o,i,z,lit,IteratorConsumerVM.allocate_iff.mp made,walk_iff.mp stepped⟩
  · rintro ⟨o,i,z,lit,made,seen⟩
    rw [select,lit]
    exact AsyncMachine.bind.mpr ⟨i,t,IteratorConsumerVM.allocate_iff.mpr made,
      relation.mpr (Flow.Runs.read_iff.mpr (relation.mp (AsyncMachine.bind.mpr
        ⟨((),z),t,isolate_trace.mpr ⟨walk_iff.mpr seen,rfl⟩,relation.mpr .done⟩)))⟩

theorem select_checked :
    Ends (select xs) h () t ↔ IteratorLazy.select h xs = some t := by
  rw [select_iff]
  refine ⟨?_,IteratorLazy.selected⟩
  rintro ⟨o,i,z,lit,made,seen⟩
  rw [IteratorLazy.select,lit]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [made]
  dsimp only
  rw [seen.run (Nat.lt_succ_self _)]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [decide_eq_true (Eq.refl xs)]
  rfl

end JsProof.JSCert.Registered.IteratorDense

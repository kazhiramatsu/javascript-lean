import JModelIteratorFactoryExecute
import JModelSeriesData

/-!
Ordered commands within an action reuse the latest heap and symbol table. The next action starts again from the method-array heap, matching the isolated callback in this client.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFactories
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
open IteratorInputs (Atom hooks context)
open IteratorPlan (Apply iterProto)
open Test262.IteratorBinding (Bound bindId bindKey)
open IteratorApply (dispatch dispatch_iff)
open IteratorDense (value value_iff)
variable {a : Apply} {s u z : IteratorApply.Env} {v : V} {b : Bound}
  {short wanted exactSlot : Bool} {x y : Atom} {ex : Option Bool}
open Test262.IteratorBinding (Mode Test Executed home)
variable {mode : Mode} {q : Test} {qs : List Test} {ms : List Apply}
  {p : Test262.IteratorBinding.Program}
open Test262.IteratorBinding (Steps Loop)

theorem steps : Steps a mode s qs z ↔ Series.Path (Edge false a mode) s qs z := by
  refine Series.by_steps ?_ ?_
  · intros
    constructor
    · intro path; cases path; rfl
    · rintro rfl; exact .nil
  · intros
    constructor
    · intro path
      cases path with
      | cons first rest => exact ⟨_,edge_iff.mpr first,rest⟩
    · exact fun ⟨_,first,rest⟩ => .cons (edge_iff.mp first) rest

theorem run_checked :
    Series.Path (Edge true a mode) s qs z ↔ Test262.IteratorBinding.run s a mode qs = some z := by
  induction qs generalizing s with
  | nil => rw [Series.empty,Test262.IteratorBinding.run,Option.some.injEq]
  | cons q qs ih =>
    rw [Series.cons,Test262.IteratorBinding.run]
    exact (exists_congr fun _ => and_congr execute_iff ih).trans Assign.bind_some_iff.symm

theorem same_history (path : Series.Path (Edge true a mode) s qs z) :
    Series.Path (Edge false a mode) s qs z := by
  induction qs generalizing s with
  | nil => exact Series.empty.mpr (Series.empty.mp path)
  | cons q qs ih =>
    obtain ⟨t,first,rest⟩ := Series.cons.mp path
    exact Series.cons.mpr ⟨t,project first,ih rest⟩

def Action (fixed : Bool) (p : Test262.IteratorBinding.Program) (h : Memory) (a : Apply) :=
  ∃ z, Series.Path (Edge fixed a p.mode) ⟨h,none,[]⟩ p.tests z

theorem looped :
    Loop p h ms ↔ Series.Inspect (Action false p) h ms := by
  induction ms with
  | nil => exact ⟨fun _ => Series.inspect_empty,fun _ => .nil⟩
  | cons a rest ih =>
    rw [Series.inspect_cons,← ih]
    constructor
    · intro path
      cases path with
      | cons first tail => exact ⟨⟨_,steps.mp first⟩,tail⟩
    · exact fun ⟨⟨_,first⟩,tail⟩ => .cons (steps.mpr first) tail

theorem loop_checked :
    Series.Inspect (Action true p) h ms ↔ Test262.IteratorBinding.loop p h ms = true := by
  induction ms with
  | nil => exact ⟨fun _ => rfl,fun _ => Series.inspect_empty⟩
  | cons a rest ih =>
    rw [Series.inspect_cons,Test262.IteratorBinding.loop,Bool.and_eq_true_iff,ih]
    refine and_congr ?_ Iff.rfl
    constructor
    · rintro ⟨_,ran⟩
      rw [run_checked.mp ran]
      rfl
    · intro accepted
      cases ran : Test262.IteratorBinding.run ⟨h,none,[]⟩ a p.mode p.tests with
      | none => rw [ran] at accepted; cases accepted
      | some z => exact ⟨z,run_checked.mpr ran⟩

end JsProof.JSCert.Registered.IteratorFactories

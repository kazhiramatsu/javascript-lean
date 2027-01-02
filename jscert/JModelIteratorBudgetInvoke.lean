import JModelIteratorBudgetCall
import JModelIteratorInputsGetter

/-!
Entry check, argument and outcome all refer to the same live state. The static check implies the getter projection. On an arbitrary heap the identity getter can witness only the latter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorBudget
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
open IteratorPlan (Apply)
open Test262.IteratorLimits (Site Trial home)
open IteratorInputs (Atom)
open IteratorApply (dispatch dispatch_iff)
variable {a : Apply} {ms : List Apply} {p : Test262.IteratorLimits.Program}
  {site : Option Site} {s u z : IteratorApply.Env} {v : V} {q : Trial} {qs : List Trial}
open Test262.IteratorLimits (hooks context invoke)
open IteratorInputVM (slot slot_get)

theorem project (ran : Ends (call site i m q) s () z) :
    Edge false site i m s q z := by
  obtain ⟨v,u,got,method,rest⟩ := call_iff.mp ran
  exact ⟨v,u,got,(slot_get (hooks site).call method).1,rest⟩

theorem lookup_gap :
    IteratorInputVM.access (hooks none).call 1 .drop IteratorInputVM.Getter.state ∧
      ¬ Ends (slot 1 .drop) IteratorInputVM.Getter.state () IteratorInputVM.Getter.state :=
  ⟨IteratorInputVM.Getter.dynamic,IteratorInputVM.Getter.no_static⟩

theorem invoke_iff :
    Ends (call site i m q) s () z ↔ invoke site i s m q = some z := by
  rw [call_iff]
  constructor
  · rintro ⟨v,u,input,read,exit,t,ran,clean,seen,rfl⟩
    have valid : IteratorInputs.intrinsicAt u.heap i m = true :=
      decide_eq_true (IteratorInputVM.slot_iff.mp read).1
    rw [relation,Flow.Linear.runs_iff,IteratorApply.dispatch_eq] at ran
    rw [invoke,evaluate_iff.mp input]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [valid,show (guard (true = true) : Option Unit) = some () from rfl]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ran]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [clean,expected_iff.mpr seen]
    rfl
  · intro ran
    obtain ⟨⟨v,u⟩,input,rest⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨exit,t⟩,called,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,clean,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,seen,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨v,u,evaluate_iff.mpr input,
      IteratorInputVM.slot_iff.mpr ⟨of_decide_eq_true (GeneratorMeta.guarded read),rfl⟩,
      exit,t,Flow.Linear.trace_iff.mpr ((IteratorApply.dispatch_eq _ _ _ _ _ _ _).trans called),
      IteratorTrace.false_of_guard clean,expected_iff.mp (GeneratorMeta.guarded seen),rfl⟩

end JsProof.JSCert.Registered.IteratorBudget

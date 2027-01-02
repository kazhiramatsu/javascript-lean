import JModelIteratorBudgetSetup

/-!
After argument evaluation, resolve the limit method and dispatch with the actual conversion hooks. The postcondition distinguishes TypeError, an allocated RangeError, and a newly suspended helper.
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
open Test262.IteratorLimits (invoke hooks expect Expected context)
open IteratorInputVM (slot)

def observe (site : Option Site) (i : ObjectId) (m : Method) (v : V)
    (before : IteratorApply.Env) (q : Trial) : Code Memory Unit :=
  (slot i m).bind fun _ =>
    (dispatch (context site) 4 m (.object i) v none).bind fun exit =>
      .read fun t => insist (!(data t).invalid) <| insist (expect before q.want (exit,t)) (.done ())

def call (site : Option Site) (i : ObjectId) (m : Method) (q : Trial) :
    Code IteratorApply.Env Unit :=
  (evaluate site q.arg).bind fun v => .read fun state =>
    IteratorApply.heap.embed (observe site i m v state q)

theorem observe_iff :
    Ends (observe site i m v s q) h () t ↔
      Ends (slot i m) h () h ∧ ∃ exit,
        Ends (dispatch (context site) 4 m (.object i) v none) h exit t ∧
        (data t).invalid = false ∧ Expected s q.want (exit,t) := by
  rw [observe,AsyncMachine.bind]
  constructor
  · rintro ⟨_,_,first,rest⟩
    cases (IteratorInputVM.slot_iff.mp first).2
    obtain ⟨exit,_,ran,last⟩ := AsyncMachine.bind.mp rest
    rw [relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,Bool.not_eq_true',
      AsyncMachine.checked,expected_iff,relation,Flow.Runs.done_iff] at last
    obtain ⟨clean,seen,_,rfl⟩ := last
    exact ⟨first,exit,ran,clean,seen⟩
  · rintro ⟨first,exit,ran,clean,seen⟩
    refine ⟨(),h,first,AsyncMachine.bind.mpr ⟨exit,t,ran,?_⟩⟩
    rw [relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,Bool.not_eq_true',
      AsyncMachine.checked,expected_iff]
    exact ⟨clean,seen,relation.mpr .done⟩

def Edge (staticOnly : Bool) (site : Option Site) (i : ObjectId) (m : Method)
    (s : IteratorApply.Env) (q : Trial) (z : IteratorApply.Env) : Prop :=
  ∃ v u, Ends (evaluate site q.arg) s v u ∧
    (if staticOnly then Ends (slot i m) u.heap () u.heap
      else IteratorInputVM.access (hooks site).call i m u.heap) ∧
    ∃ exit t, Ends (dispatch (context site) 4 m (.object i) v none) u.heap exit t ∧
      (data t).invalid = false ∧ Expected u q.want (exit,t) ∧ z = {u with heap := t}

theorem call_iff :
    Ends (call site i m q) s () z ↔ Edge true site i m s q z := by
  rw [call,AsyncMachine.bind]
  constructor
  · rintro ⟨v,u,got,rest⟩
    rw [relation,Flow.Runs.read_iff,← relation,IteratorApply.embedded] at rest
    obtain ⟨t,observed,rfl⟩ := rest
    obtain ⟨read,exit,ran,clean,seen⟩ := observe_iff.mp observed
    exact ⟨v,u,got,read,exit,t,ran,clean,seen,rfl⟩
  · rintro ⟨v,u,got,read,exit,t,ran,clean,seen,rfl⟩
    exact ⟨v,u,got,relation.mpr (Flow.Runs.read_iff.mpr (relation.mp
      (IteratorApply.embedded.mpr ⟨t,observe_iff.mpr ⟨read,exit,ran,clean,seen⟩,rfl⟩)))⟩

theorem projected :
    Edge false site i m s q z ↔ Test262.IteratorLimits.Invoked site i s m q z := by
  constructor
  · rintro ⟨v,u,got,read,exit,t,ran,clean,seen,rfl⟩
    exact ⟨v,u,(exit,t),evaluate_iff.mp got,IteratorApply.read_iff.mp read,
      dispatch_iff.mp ran,clean,seen,rfl⟩
  · rintro ⟨v,u,⟨exit,t⟩,got,read,ran,clean,seen,rfl⟩
    exact ⟨v,u,evaluate_iff.mpr got,IteratorApply.read_iff.mpr read,exit,t,
      dispatch_iff.mpr ran,clean,seen,rfl⟩

end JsProof.JSCert.Registered.IteratorBudget

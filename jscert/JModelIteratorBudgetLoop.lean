import JModelIteratorBudgetInvoke
import JModelIteratorSequence

/-!
A complete method iteration runs every trial in order. The next method inherits both the final heap and the symbol identities from the previous block.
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
open Test262.IteratorLimits (Steps Loop run loop invoke)
open IteratorSequence (Sequence)

theorem steps :
    Steps site i m s qs z ↔ Series.Path (Edge false site i m) s qs z := by
  refine Series.by_steps ?_ ?_
  · intros
    constructor
    · intro path; cases path; rfl
    · rintro rfl; exact .nil
  · intros
    constructor
    · intro path
      cases path with
      | cons first rest => exact ⟨_,projected.mpr first,rest⟩
    · exact fun ⟨_,first,rest⟩ => .cons (projected.mp first) rest

def group (site : Option Site) (i : ObjectId) (p : Test262.IteratorLimits.Program)
    (s : IteratorApply.Env) (a : Apply) (z : IteratorApply.Env) :=
  Series.Path (Edge false site i a.method) s p.trials z

theorem looped :
    Loop p site i s ms z ↔ Series.Path (group site i p) s ms z := by
  refine Series.by_steps ?_ ?_
  · intros
    constructor
    · intro path; cases path; rfl
    · rintro rfl; exact .nil
  · intros
    constructor
    · intro path
      cases path with
      | cons first rest => exact ⟨_,steps.mp first,rest⟩
    · exact fun ⟨_,first,rest⟩ => .cons (steps.mpr first) rest

def block (site : Option Site) (i : ObjectId) (p : Test262.IteratorLimits.Program) (a : Apply) :=
  Flow.Series.compile (call site i a.method) p.trials

def schedule (site : Option Site) (i : ObjectId) (p : Test262.IteratorLimits.Program) :=
  Flow.Series.compile (block site i p)

theorem block_iff :
    Ends (block site i p a) s () z ↔ Test262.IteratorLimits.run site i a.method s p.trials = some z :=
  IteratorSequence.execute (p:=call site i a.method) (run:=Test262.IteratorLimits.run site i a.method)
    (step:=fun h q => invoke site i h a.method q) invoke_iff (fun _ => rfl) (fun _ _ _ => rfl)

theorem schedule_iff :
    Ends (schedule site i p ms) s () z ↔ loop p site i s ms = some z :=
  IteratorSequence.execute (p:=block site i p) (run:=loop p site i)
    (step:=fun h a => Test262.IteratorLimits.run site i a.method h p.trials) block_iff (fun _ => rfl) (fun _ _ _ => rfl)

theorem project_all (ran : Ends (schedule site i p ms) s () z) :
    Series.Path (group site i p) s ms z := by
  refine IteratorSequence.project (p:=block site i p) ?_ ran
  intro s a t inner
  exact IteratorSequence.project (p:=call site i a.method) project inner

end JsProof.JSCert.Registered.IteratorBudget

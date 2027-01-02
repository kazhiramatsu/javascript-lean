import FlowEvalStrictnessHandler

/-!
Outer transfer to the handler is decided by the actual completion.
Strictness is inferred from a successful local declaration. The return
value is the source directive's value for an otherwise empty block, or
undefined after UpdateEmpty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalStrictnessComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalResult (Site)
open AnnexEval (State)
open EvalStrictness (Place)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff globals functions lift_store
    readGlobal readGlobal_eq declare declare_eq overwrite overwrite_eq)
variable {s t u : State} {caller direct strict flag : Bool} {site : Site} {text : Text}
  {v : V} {c : EvalResult.Completion} {pos : Place}
open EvalStrictness (UnitBody readBody start reference throwMissing ctor errWorld afterBlock caught
    Increment Scenario)


def afterDeclaration : UnitBody × EvalResult.Completion → Code State Unit
  | (⟨_,.declare _⟩,.normal _) => handler
  | _ => .blocked "expected normal completion of a local declaration"

def scope (site : Site) (text : Text) : Code State Unit :=
  privateStart.bind fun _ => (invoke site text).bind afterDeclaration

theorem scope_read (hit : Trace (scope site text) start () t) :
    ∃ flag pos, readBody text = some ⟨flag,.declare pos⟩ ∧ site.strict flag = true := by
  obtain ⟨_,_,rest⟩ := then_iff.mp hit
  obtain ⟨⟨⟨flag,kind⟩,c⟩,_,call,last⟩ := bind_iff.mp rest
  obtain ⟨read,result,body,_⟩ := body_iff.mp call
  cases kind with
  | declare pos => exact ⟨_,_,read,(private_scope body).1⟩
  | assign | count =>
    rw [Trace,trace_iff] at last
    cases c <;> cases last

theorem close_block (flag : Bool) (pos : Place) :
    store (afterDeclaration (⟨flag,.declare pos⟩,EvalResult.transfer (pos.raw flag)))
      afterBlock = some caught := by
  cases pos <;> cases flag <;> exact handler_eq

theorem scope_run (read : readBody text = some ⟨flag,.declare pos⟩)
    (enabled : site.strict flag = true) :
    Trace (scope site text) start () caught := by
  have hit := EvalStrictness.scope read enabled
  exact then_iff.mpr ⟨_,store_trace.mpr private_start,
    bind_iff.mpr ⟨_,_,invoke_iff.mpr ⟨read,hit.nested⟩,store_trace.mpr (close_block flag pos)⟩⟩

theorem scope_iff : Trace (scope site text) start () t ↔
    t = caught ∧ ∃ flag pos, readBody text = some ⟨flag,.declare pos⟩ ∧
      EvalStrictness.BlockRun site text pos flag := by
  constructor
  · intro hit
    obtain ⟨flag,pos,read,enabled⟩ := scope_read hit
    exact ⟨(AnnexEvalComposition.unique hit (scope_run read enabled)).2,
      _,_,read,EvalStrictness.scope read enabled⟩
  · rintro ⟨rfl,_,_,read,run⟩
    exact scope_run read run.strictCode

def afterWrite : UnitBody × EvalResult.Completion → Code State Unit
  | (⟨true,.assign⟩,.thrown e) => examine e
  | _ => .blocked "strict assignment must throw"

def write (caller : Bool) (text : Text) : Code State Unit :=
  (invoke ⟨caller,true⟩ text).bind afterWrite

theorem rejected (hit : Trace (write caller text) start () t) :
    readBody text = some ⟨true,.assign⟩ := by
  obtain ⟨⟨⟨flag,kind⟩,c⟩,_,call,last⟩ := bind_iff.mp hit
  have read := (invoke_iff.mp call).1
  cases flag <;> cases kind
  all_goals first | exact read | rw [Trace,trace_iff] at last; cases c <;> cases last

theorem write_run (caller : Bool) (read : readBody text = some ⟨true,.assign⟩) :
    Trace (write caller text) start () (reference start).2 := by
  have hit := EvalStrictness.strictWrite read caller
  exact bind_iff.mpr ⟨_,_,invoke_iff.mpr ⟨read,hit.rejected⟩,
    examine_iff.mpr ⟨hit.inheritedCtor,rfl⟩⟩

theorem write_iff : Trace (write caller text) start () t ↔
    t = (reference start).2 ∧ readBody text = some ⟨true,.assign⟩ ∧
      EvalStrictness.StrictWrite caller text := by
  constructor
  · intro hit
    have read := rejected hit
    exact ⟨(AnnexEvalComposition.unique hit (write_run caller read)).2,
      read,EvalStrictness.strictWrite read caller⟩
  · rintro ⟨rfl,read,_⟩;exact write_run caller read

end JsProof.Test262.EvalStrictnessComposition

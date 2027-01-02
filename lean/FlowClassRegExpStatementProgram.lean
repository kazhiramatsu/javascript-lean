import FlowClassRegExpStatementBody

/-! The statement plan and executable driver have exactly the same result,
    including completion kind, object identity, heap and scope. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpStatement.StatementFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch isolate)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V allocate fire fires)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open StringFlags (Realm)
open RegExpModifier (initial createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff)
open RegExpContext.ContextFlow (heapCell Plan)
open Flow.Linear (Cell)
open ReturnFlowComposition (follow follow_eq)

def Trace (strict : Bool) (p : Program) (h : World) (answer : RValue) (t : Realm) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (execute strict p) ⟨h,{}⟩)
    (Flow.VM.start (.done answer) t)

theorem trace_iff {strict p h answer t} :
    Trace strict p h answer t ↔ ∃ i, run h p = some (i,t) ∧ answer = produced i :=
  Flow.VM.execution_iff.trans execute_iff

theorem exact_iff {strict p h i t} :
    Trace strict p h (produced i) t ↔ run h p = some (i,t) := by
  rw [trace_iff]
  refine ⟨?_,fun hit => ⟨i,hit,rfl⟩⟩
  rintro ⟨_,hit,eq⟩
  cases eq
  exact hit

theorem independent {strict p h v r} (ok : Trace strict p h v r) (mode : Bool) :
    Trace mode p h v r :=
  trace_iff.mpr (trace_iff.mp ok)

theorem fresh {strict p h v r} (ok : Trace strict p h v r) :
    ∃ i, v = produced i ∧ Evaluated h p i r ∧ r.heap.node i = some StringFlags.literal ∧
      StringFlags.original r.scope i = some p.pattern.code := by
  obtain ⟨i,hit,answer⟩ := trace_iff.mp ok
  exact ⟨i,answer,evaluated hit,fresh_literal (evaluated hit)⟩

end JsProof.Test262.RegExpStatement.StatementFlow

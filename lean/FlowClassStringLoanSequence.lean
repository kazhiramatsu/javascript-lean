import FlowClassStringLoanGuard

/-! Hoist the optional result, evaluate declarations and resolve any
    borrowed method once. Every subsequent guard uses the current heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringLoan.GuardFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (World)
open StringCoercion (Call Frame)
open StringCoercion.ScopeFlow (heap)
open StringMethodLoan (Site)
open StringSplitOrder (Methods)
open Values (Datum)

def prepare (s : Site) (p : Setup) : Flow.Linear.Code Frame Unit :=
  .read fun f => .write ⟨hoisted f.heap p.hoist,[]⟩
    (StringCoercion.ScopeFlow.setup p.declarations s p.target)

theorem prepare_iff {s p h t} :
    Runs machine (prepare s p) ⟨h,[]⟩ () t ↔ Prepared s h p t := by
  rw [prepare,Runs.read_iff,Runs.write_iff,StringCoercion.ScopeFlow.setup_iff]
  rfl

def program (s : Site) (step : Step) (p : Program) : Flow.Linear.Code Frame Unit :=
  (prepare s p.scope).bind fun _ => .read fun f =>
    heap.embed (chain step f.methods (p.first :: p.rest))

def Complete (s : Site) (h : World) (step : Step) (p : Program) :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program s step p) ⟨h,[]⟩)
    (Flow.VM.start (.done ()) t)

theorem complete_iff {step post} (ok : Models step post) {s h p} :
    Complete s h step p ↔ Checked s h post p := by
  constructor
  · rintro ⟨t,trace⟩
    obtain ⟨_,f,start,rest⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨u,ran,_⟩ := heap.frame.mp (Runs.read_iff.mp rest)
    exact ⟨f,u,prepare_iff.mp start,(skipped_iff ok).mp ran⟩
  rintro ⟨f,u,start,ran⟩
  refine ⟨⟨u,f.methods⟩,Flow.VM.execution_iff.mpr ?_⟩
  exact .bind (prepare_iff.mpr start)
    (.read (heap.frame.mpr ⟨u,(skipped_iff ok).mpr ran,rfl⟩))

end JsProof.Test262.StringLoan.GuardFlow

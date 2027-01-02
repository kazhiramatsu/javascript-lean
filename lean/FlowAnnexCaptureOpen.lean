import FlowAnnexCapturePublish

/-!
Switch from the mutable environment to a captured frame. The state at
the end of the declaration operation becomes the state used by the call.
The reference is recovered through the binding that was actually written.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexCaptureComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open AnnexCapture (Frame)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {v r q : V} {strict : Bool} {x y z : Frame} {n i : Nat}
  {p : AnnexCapture.Program} {h : Home} {b : Block}


open AnnexBarrierComposition (instantiate instantiate_iff)
open AnnexCapture (Opened)
def enter (p : AnnexCapture.Program) : Code State (Nat × V) :=
  (seed p.home).bind fun _ =>
    (instantiate p.home [] p.block.form).bind fun _ =>
      (publish p.home p.block).bind fun f =>
        (exportFresh p.home).bind fun i => .done (i,f)

theorem enter_iff : Trace (enter p) {} (x.ref,x.cell) x.state ↔
    ∃ s t u, Opened p s t u x := by
  rw [enter,then_iff]
  constructor
  · rintro ⟨s,declared,more⟩
    obtain ⟨t,prepared,created⟩ := then_iff.mp more
    obtain ⟨_,u,block,tail⟩ := bind_iff.mp created
    obtain ⟨_,_,captured,done⟩ := bind_iff.mp tail
    obtain ⟨eq,rfl⟩ := done_iff.mp done
    cases eq
    have a := publish_iff.mp block
    have b := export_iff.mp captured
    exact ⟨s,t,u,(seed_eq _).symm.trans (store_trace.mp declared),
      instantiate_iff.mp prepared,a.1,b.1,a.2,b.2⟩
  · rintro ⟨s,t,u,o⟩
    exact ⟨s,store_trace.mpr ((seed_eq _).trans o.declared),
      then_iff.mpr ⟨t,instantiate_iff.mpr o.prepared,
        bind_iff.mpr ⟨x.cell,u,publish_iff.mpr ⟨o.publish,o.frame⟩,
          bind_iff.mpr ⟨x.ref,x.state,export_iff.mpr ⟨o.reference,o.caller⟩,
            done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩⟩

def start (p : AnnexCapture.Program) : Code Frame Unit :=
  (isolate {} (enter p)).bind fun | ((i,f),s) => .write ⟨i,f,s⟩ (.done ())

theorem start_iff : Trace (start p) y () x ↔ ∃ s t u, Opened p s t u x := by
  rw [start,bind_iff,← enter_iff]
  constructor
  · rintro ⟨⟨⟨i,f⟩,s⟩,mid,begin,done⟩
    have a := (isolate_trace.mp begin).1
    have eq : (⟨i,f,s⟩ : Frame) = x := Option.some.inj (store_trace.mp done)
    cases eq
    exact a
  · intro run
    exact ⟨((x.ref,x.cell),x.state),y,isolate_trace.mpr ⟨run,rfl⟩,store_trace.mpr rfl⟩

end JsProof.Test262.AnnexCaptureComposition

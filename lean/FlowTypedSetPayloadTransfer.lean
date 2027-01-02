import FlowTypedSetPayloadRead
import FlowTypedTransferResume
import FlowTypedSetStoreHistory

/-! Copy and inspect on the same output heap. The VM returns the
actual transfer result after inspecting it. Its predicted bytes follow
from the original byte-level copying relation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetPayloadComposition
open TypedSetPayload
open TypedSetCopy (EqualKind EqualBytes Payload srcBytes dstBytes source destination slots load)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (rawCopy rawOps remote End)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Family Factory Features floats Visits)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (followed)
variable {h t : Bytes} {p : TypedSetPayload.Program} {n : Nat}
  {f : Factory} {e : Element} {z : End Bytes} {le : Bool}
open TypedSequencePlans (Eventually)
open TypedArrayFactoryComposition (build actual build_iff)
open TypedSetStoreComposition (assertResult assert_iff)
open Flow.TypedTransfer (rawPort raw_models)
open TypedTransferPlans (run before_iff observe_iff)
open TypedArraySetup (Built)

def result (n : Nat) (h : Bytes) (f : Factory) (e : Element) : End Bytes :=
  ⟨.result,.normal,⟨[],rawCopy (source n e f) (destination n e) 0 h⟩⟩

def post (n : Nat) (f : Factory) (e : Element) (z : End Bytes) : Code Unit (End Bytes) :=
  (inspect n e f z.heap.extra).bind fun _ => .done z

theorem post_iff {out : End Bytes} : Trace (post n f e z) () out () ↔
    EqualBytes n e f z.heap.extra ∧ z = out := by
  rw [post,followed,inspect_iff,Trace,Flow.VM.execution_iff,Flow.Runs.done_iff]
  exact and_congr Iff.rfl (and_iff_left rfl)

def step (n : Nat) (h : Bytes) (fuel : Nat) (f : Factory) (e : Element) :=
  let a := source n e f
  let b := destination n e
  (assertResult (build (.via n) e f) (actual (.via n) e f)).bind fun _ =>
    (assertResult (build (.direct n) e .passthrough) (actual (.direct n) e .passthrough)).bind
      fun _ =>
        (run (rawPort (slots a b) (load a b)) (remote a b .undef)
          (rawOps (slots a b) (load a b)) ⟨[],h⟩ .start fuel).bind (post n f e)

def Case (n : Nat) (h : Bytes) (f : Factory) (e : Element) :=
  Eventually (fun fuel => Trace (step n h fuel f e) () (result n h f e) ())

theorem case_iff (live : TypedSetCopy.Pair (source n e f) (destination n e) n n) :
    Case n h f e ↔ Built (.via n) e f ∧ Built (.direct n) e .passthrough ∧
      ∃ t, EqualKind (source n e f) (destination n e) .undef 0 n n h t ∧
        EqualBytes n e f t := by
  unfold Case step
  dsimp only
  rw [before_iff,assert_iff,build_iff,and_iff_left rfl,before_iff,assert_iff,build_iff,
    and_iff_left rfl,observe_iff (raw_models _ _)]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨z,ran,ok⟩
    obtain ⟨eq,rfl⟩ := post_iff.mp ok
    exact ⟨_,⟨ran,Objects.TypedArrays.Transfer.copied (a:=source n e f) (b:=destination n e)
      rfl live.source.size live.target.size
      (Nat.le_of_eq (Nat.zero_add n)) h⟩,eq⟩
  · rintro ⟨t,done,eq⟩
    have copied := done.exact.transfer.exact
    exact ⟨_,done.run,post_iff.mpr ⟨eq,by rw [result,copied]; rfl⟩⟩

end JsProof.Test262.TypedSetPayloadComposition

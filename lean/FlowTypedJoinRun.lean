import FlowClassJoinRun
import ObjectTypedJoin

/-! A typed join snapshots the witness length once. The shared
separator and element plans can observe new state on every read.
A missing length bypasses even the separator conversion. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedJoining
open Objects (Heap)
open Objects.TypedArrays (Witness)
open Values (Text)
open ObjectEffect (Code next chain)
open Effect (Implements)
open JoinSchedule (Methods Models separator separator_iff scan scan_iff)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {m : Methods S Q R} {ops : Objects.ArrayJoin.Ops S}

def invoke (m : Methods S Q R) (w : Witness) (sep : Objects.Value) : Code S Q R Text :=
  match w.length with
  | none => .done .typeError
  | some n => next (separator m sep) fun s => scan m ⟨w.id,n,s⟩ 0 [] n

theorem invoke_iff (ok : Models sys m ops) (w : Witness) (sep : Objects.Value) :
    Implements sys (invoke m w sep) (fun h => Objects.TypedArrays.Join.run ops w h sep) := by
  intro h out t
  dsimp only
  unfold invoke Objects.TypedArrays.Join.run
  cases w.length with
  | none => exact Implements.done _
  | some n =>
    exact chain (separator_iff ok sep)
      (g:=fun s h => Objects.ArrayJoin.scan ops ⟨w.id,n,s⟩ h 0 [] n)
      (k:=fun s => scan m ⟨w.id,n,s⟩ 0 [] n)
      (fun s => scan_iff ok ⟨w.id,n,s⟩ 0 [] n)

theorem trace {e : Expansion (Heap S) Q R} (ok : Models (plain e) m ops)
    {w sep h out t} :
    VM.Trace e (VM.start (invoke m w sep) h) (VM.start (.done out) t) ↔
      Objects.TypedArrays.Join.Joined ops w h sep (out,t) :=
  (Implements.trace (invoke_iff ok w sep)).trans Objects.TypedArrays.Join.joined_iff

end JsProof.Flow.TypedJoining

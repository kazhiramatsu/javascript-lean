import FlowBindProgram
import FlowForwardProfile
import ObjectBoundMetadataRules

/-!
Compare the entire bind algorithm with the Test262 ordinary metadata
semantics. Each read includes the actual accessor effects on the heap.
No result can be inferred for a missing object or unsupported read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Binding.Profile
open Forward.Profile (Call Code Match Sys lift)
open Objects.BoundProperties (lengthKey nameKey)
open Objects.BoundMetadata (setInfo lengthValue nameValue label)
open Observation (exit)

variable {S : Type} {call : Objects.Calls S} {sys : Sys S}
  {h t : Objects.Heap S} {target captured i : Nat} {v : Val}

def ops (call : Objects.Calls S) : Ops (Objects.Heap S) Call S where
  heap := id
  put := fun _ t => t
  ownLength := fun _ o => (o.own lengthKey).isSome
  read := fun i k => lift fun t => Objects.get call t i k (.object i) t.nodes.length
  publish := fun _ _ t => t

theorem finish :
    Match sys h (Binding.finish (ops call) i v) (Objects.BoundMetadata.finish i v h) := by
  unfold Binding.finish Objects.BoundMetadata.finish
  apply Corresponds.read
  dsimp only [ops,id]
  by_cases fits : (label v).length ≤ 9007199254740991
  · rw [ite_eq_left fits,ite_eq_left fits]
    cases setInfo h i nameKey (nameValue v) with
    | none => exact Corresponds.blocked _
    | some => exact Corresponds.write (Corresponds.pure rfl)
  · rw [ite_eq_right fits,ite_eq_right fits]
    exact Corresponds.blocked _

theorem length :
    Match sys h (Binding.length (ops call) i target captured v) (do
      let b ← setInfo h i lengthKey (lengthValue captured v)
      Objects.Outcome.after (Objects.get call b target nameKey (.object target) b.nodes.length)
        (Objects.BoundMetadata.finish i)) := by
  unfold Binding.length
  apply Corresponds.read
  dsimp only [ops,id]
  cases setInfo h i lengthKey (lengthValue captured v) with
  | none => exact Corresponds.blocked _
  | some b =>
    apply Corresponds.write
    exact (Match.lifted (fun t => Objects.get call t target nameKey (.object target)
      t.nodes.length)).bind fun _ _ => finish

theorem readLength (o : Objects.Object) :
    Match sys h (Binding.readLength (ops call) target o)
      (Objects.BoundMetadata.readLength call target o h) := by
  unfold Objects.BoundMetadata.readLength
  change Match _ _ (if (o.own lengthKey).isSome then (ops call).read target lengthKey
    else Callback.Algorithm.pure .undef) _
  cases o.own lengthKey
  · exact Corresponds.pure rfl
  · exact Match.lifted (fun t => Objects.get call t target lengthKey (.object target)
      t.nodes.length)

theorem create :
    Match sys h (Binding.create (ops call) target captured)
      (Objects.BoundMetadata.bind call target captured h) := by
  unfold Binding.create Objects.BoundMetadata.bind
  apply Corresponds.read
  dsimp only [ops,id]
  cases h.node target with
  | none => exact Corresponds.blocked _
  | some o =>
    apply Corresponds.write
    exact (readLength o).bind fun _ _ => length

theorem trace_iff {e : Expansion (Objects.Heap S) Call Reply}
    {out : Objects.Completion Nat} :
    VM.Trace e (VM.start (Binding.create (ops call) target captured) h)
        (VM.start (.done (exit id out)) t) ↔
      Objects.BoundMetadata.bind call target captured h = some (out,t) :=
  VM.execution_iff.trans create.iff

theorem bound_iff {out : Objects.Completion Nat} :
    Runs sys (Binding.create (ops call) target captured) h (exit id out) t ↔
      Objects.BoundMetadata.Bound call target captured h (out,t) :=
  create.iff.trans Objects.BoundMetadata.bind_iff

theorem unsupported {a : Exit Nat} (noneHere : Objects.BoundMetadata.bind call target captured h = none) :
    ¬ Runs sys (Binding.create (ops call) target captured) h a t :=
  Match.unsupported create noneHere a

end JsProof.Flow.Binding.Profile

import FlowCallbackProgram
import ObjectBoundMetadata

/-!
Function.prototype.bind (§20.2.3.2). Ordinary targets share one
allocation and metadata sequence across both interpretations. Length
is read only for an own property, but name uses [[Get]] unconditionally.
The wrapper becomes callable after both definitions have succeeded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Binding
open Callback (Job)
open Callback.Algorithm (bind pure)
open Objects.BoundProperties (lengthKey nameKey)
open Objects.BoundMetadata (setInfo shell lengthValue nameValue label)

structure Ops (W Q S : Type) where
  heap : W → Objects.Heap S
  put : W → Objects.Heap S → W
  ownLength : Nat → Objects.Object → Bool
  read : Nat → Key → Job W Q Val
  publish : Nat → Values.Text → Objects.Heap S → Objects.Heap S

variable {W Q S : Type}

def finish (ops : Ops W Q S) (id : Nat) (v : Val) : Job W Q Nat :=
  .read fun s =>
    if (label v).length ≤ 9007199254740991 then
      match setInfo (ops.heap s) id nameKey (nameValue v) with
      | none => .blocked "invalid bound name descriptor"
      | some t => .write (ops.put s (ops.publish id (label v) t)) (pure id)
    else .blocked "bound name exceeds string limit"

def length (ops : Ops W Q S) (id target captured : Nat) (v : Val) : Job W Q Nat :=
  .read fun s =>
    match setInfo (ops.heap s) id lengthKey (lengthValue captured v) with
    | none => .blocked "invalid bound length descriptor"
    | some t => .write (ops.put s t) (bind (ops.read target nameKey) (finish ops id))

def readLength (ops : Ops W Q S) (target : Nat) (o : Objects.Object) : Job W Q Val :=
  if ops.ownLength target o then ops.read target lengthKey else pure .undef

def create (ops : Ops W Q S) (target captured : Nat) : Job W Q Nat :=
  .read fun s =>
    let h := ops.heap s
    match h.node target with
    | none => .blocked "dangling bind target"
    | some o =>
      let (id,t) := h.allocate (shell o)
      .write (ops.put s t)
        (bind (readLength ops target o) (length ops id target captured))

end JsProof.Flow.Binding

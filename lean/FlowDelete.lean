import FlowProperty
import ObjectDelete

/-!
Strict delete evaluates its operand as a reference and never calls a
getter for the target. Omitted intrinsic descriptors and opaque functions
cannot justify a successful deletion. String wrappers have only fixed
length and indexed own properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Act

def omittedOwn (m : Module) (i : Nat) (k : Key) : Bool :=
  (i = 0 && intrinsic k) || (i = Module.arrayProto m && arrayIntrinsic k)

def canDelete (m : Module) (h : Heap) (i : Nat) (k : Key) : Bool :=
  !Module.opaqueFunction m h i && !omittedOwn m i k

def deleteAt (m : Module) (i : Nat) (k : Key) : Action Val :=
  .read fun s =>
    if Proxy.exotic s.heap i then .send (.intercept i (.remove k true))
    else if canDelete m s.heap i k then
      writeResult s (flag true) (Objects.Deletion.remove s.heap i k)
    else .blocked "omitted own descriptor"

def deleteMember (m : Module) (base raw : Val) : Action Val :=
  match base with
  | .primitive .null | .primitive .undef => stop .typeError
  | _ => bind (toKey m raw) fun k =>
    match base with
    | .object i => deleteAt m i k
    | .primitive (.text s) =>
      if k = Objects.Assign.lengthKey ∨ (Objects.StringIndex.property s k).isSome then
        stop .typeError
      else pure (flag true)
    | _ => pure (flag true)

end JsProof.Flow.Act

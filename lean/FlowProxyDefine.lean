import FlowProxyOwn
import ObjectArrayForward

/-!
Descriptor conversion passes exactly the supplied fields to a trap.
A non-strict internal rejection remains a Boolean, while an exception
from a conversion or a trap propagates in both modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects (Object Descriptor)
open Objects.Properties (Fields Field)
open Objects.Arrays (element ordinary changeSize lengthOf)
open Objects.Assign (lengthKey)

def pair (k : Field) (v : Option Val) : List (Key × Descriptor) :=
  v.toList.map fun x => (k.key,.fresh x)

def fromFields (d : Fields) : Object :=
  {prototype := some 0,properties :=
    pair .value d.value ++ pair .writable (d.writable.map flag) ++
    pair .getter (d.getter.map Defs.asValue) ++ pair .setter (d.setter.map Defs.asValue) ++
    pair .enumerable (d.enumerable.map flag) ++ pair .configurable (d.configurable.map flag)}

def describe (d : Fields) : Action Val :=
  .read fun s =>
    let (id,h) := s.heap.allocate (fromFields d)
    .write {s with heap := h} (Act.pure (.object id))

def storeArray (s : World) (i : Nat) (edit : Bool × Object) : Action Bool :=
  .write {s with heap := s.heap.setNode i edit.2} (Act.pure edit.1)

def arrayDefine (s : World) (i : Nat) (o : Object) (k : Key) (d : Fields) : Action Bool :=
  match lengthOf o with
  | none => .blocked "array invariant"
  | some (n,w) =>
    if k = lengthKey then
      match d.value with
      | none => storeArray s i (ordinary o d)
      | some v => Act.bind (ArrayStore.asNumber v) fun x =>
        match Objects.Arrays.asLength x with
        | none => Act.stop .rangeError
        | some size => storeArray s i (changeSize o n w d size)
    else match element o n w k d with
      | none => Act.pure false
      | some t => storeArray s i (true,t)

def ordinaryDefine (m : Module) (k : Key) (d : Fields) (i : Nat) : Action Bool :=
  onNode i fun s o =>
    if diagnostics s.heap i k then .blocked "error diagnostic"
    else if !visible m i k || Module.opaqueFunction m s.heap i then .blocked "intrinsic descriptor target"
    else if isArray s.heap i then arrayDefine s i o k d
    else match Objects.Properties.define o k d with
      | none => Act.pure false
      | some changed => .write {s with heap := s.heap.setNode i changed} (Act.pure true)

def define (m : Module) (i : Nat) (k : Key) (d : Fields) : Action Bool :=
  through m i (key "defineProperty") (ordinaryDefine m k d) fun f handler target =>
    Act.bind (describe d) fun obj =>
    Act.bind (trap f handler target [keyValue k,obj]) fun v =>
      if !truth v then Act.pure false
      else Act.bind (own m target k) fun current =>
        Act.bind (openCheck target) fun flex =>
          validated (Objects.Integrity.Proxy.honorsDefine (snapshot k current flex) k d) true

def receiver (m : Module) (i : Nat) (k : Key) (v : Val) (strict : Bool) : Action Val :=
  Act.bind (own m i k) fun current =>
    match current with
    | none => Act.bind (define m i k (Objects.Arrays.Forward.fresh v)) (answer strict v)
    | some (.data _ true ..) =>
      Act.bind (define m i k (Objects.Arrays.Forward.only v)) (answer strict v)
    | _ => answer strict v false

def install (m : Module) (i : Nat) (k : Key) (d : Fields) : Action Val :=
  Act.bind (define m i k d) (answer true (.object i))

def commit (m : Module) (i : Nat) : Objects.Properties.Entries → Action Val
  | [] => Act.pure (.object i)
  | (k,d) :: ds =>
    Act.bind (install m i k d) fun _ => commit m i ds

end JsProof.Flow.Proxy

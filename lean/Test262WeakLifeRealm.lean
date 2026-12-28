import Test262WeakLifeRead

/-!
Ordinary data properties of the two prototypes and their constructors.
Function.prototype.call comes from the existing collection realm.
A data property spelled like an internal slot does not insert any slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakLife
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (State Leaf value bound verifyRead)
open Weak (Method Frame Action Reply)

def firstId := KeyedTable.realm.nodes.length

def ctor : Brand → ObjectId
  | .ref => firstId
  | .registry => firstId + 1

def proto : Brand → ObjectId
  | .ref => firstId + 2
  | .registry => firstId + 3

def fn : Method → ObjectId
  | .deref => firstId + 4
  | .register => firstId + 5
  | .unregister => firstId + 6

def intrinsic (b : Brand) : Object :=
  (ObjectBox.functionObject 1).put (key "prototype") (.data (.object (proto b)) false false false)

def prototype (b : Brand) : Object :=
  let o : Object := {prototype := some ObjectBox.Brand.ordinary.prototype}
  let o := o.put (key "constructor") (.data (.object (ctor b)) true false true)
  b.method.foldl (fun o m => o.put (key (label m)) (.data (.object (fn m)) true false true)) o

def initial : State :=
  let h := KeyedTable.realm
  {heap := {h with nodes := h.nodes ++ [intrinsic .ref,intrinsic .registry,
    prototype .ref,prototype .registry,ObjectBox.functionObject 0,ObjectBox.functionObject 2,
    ObjectBox.functionObject 1]}}

def identify (i : ObjectId) : Option Method :=
  if i = fn .deref then some .deref
  else if i = fn .register then some .register
  else if i = fn .unregister then some .unregister
  else none

def callable (s : State) : V → Bool
  | .object id => id == ctor .ref || id == ctor .registry || (identify id).isSome ||
      ObjectBox.callable s.heap id
  | _ => false

def function (s : State) : V × State :=
  let (i,h) := s.heap.allocate (ObjectBox.functionObject 0)
  let h := {h with extra := {h.extra with functions := (i,Objects.Value.undef)::h.extra.functions}}
  (.object i,{s with heap := h})

def decoy (s : State) (prop : Text) : V × State :=
  let (v,t) := KeyedTable.make s KeyedTable.object
  KeyedTable.make t (KeyedTable.object.put (.string prop) (.fresh v))

def readProto (s : State) (b : Brand) :=
  verifyRead s.heap (ctor b) (key "prototype") (.object (proto b))

def Proto (s : State) (b : Brand) :=
  ClassBoxed.Data s.heap (ctor b) (key "prototype") (.object (proto b))

def methodRead (s : State) (i : ObjectId) (m : Method) :=
  verifyRead s.heap i (key (label m)) (.object (fn m))

def MethodRead (s : State) (i : ObjectId) (m : Method) :=
  ClassBoxed.Data s.heap i (key (label m)) (.object (fn m))

def eval (s : State) : Operand → Option (V × State)
  | .leaf x => KeyedTable.value s x
  | .closure => some (function s)
  | .decoy prop => some (decoy s prop)
  | .ctor b => some (.object (ctor b),s)
  | .proto b => do
    readProto s b
    return (.object (proto b),s)
  | .detached m => do
    readProto s (home m)
    methodRead s (proto (home m)) m
    return (.object (fn m),s)
  | .weakTable b => KeyedTable.construct s (.direct b) .omit

def Evaluated (s : State) (v : V) (t : State) : Operand → Prop
  | .leaf x => KeyedTable.value s x = some (v,t)
  | .closure => function s = (v,t)
  | .decoy prop => decoy s prop = (v,t)
  | .ctor b => (.object (ctor b),s) = (v,t)
  | .proto b => Proto s b ∧ (.object (proto b),s) = (v,t)
  | .detached m => Proto s (home m) ∧ MethodRead s (proto (home m)) m ∧
      (.object (fn m),s) = (v,t)
  | .weakTable b => KeyedTable.Constructed s (.direct b) .omit v t

theorem identified (m : Method) : identify (fn m) = some m := by cases m <;> rfl

theorem prototypes (b : Brand) : Proto initial b := by
  cases b <;> exact KeyedTable.verify_iff.mp rfl

theorem methods (m : Method) : MethodRead initial (proto (home m)) m ∧
    ClassBoxed.Data initial.heap (fn m) (key "call") (.object KeyedTable.callId) := by
  cases m <;> exact ⟨KeyedTable.verify_iff.mp rfl,KeyedTable.verify_iff.mp rfl⟩

theorem evaluated {s t v a} (ok : eval s a = some (v,t)) : Evaluated s v t a := by
  cases a with
  | leaf => exact ok
  | closure | decoy | ctor => exact Option.some.inj ok
  | proto =>
    obtain ⟨⟨⟩,read,result⟩ := unpack ok
    exact ⟨KeyedTable.verify_iff.mp read,Option.some.inj result⟩
  | detached =>
    obtain ⟨⟨⟩,read,more⟩ := unpack ok
    obtain ⟨⟨⟩,found,result⟩ := unpack more
    exact ⟨KeyedTable.verify_iff.mp read,KeyedTable.verify_iff.mp found,Option.some.inj result⟩
  | weakTable => exact KeyedTable.construct_iff.mp ok
end JsProof.Test262.WeakLife

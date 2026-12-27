import Test262ClassFieldValueRead

/-!
An ordinary class heap and two finite maps. Lexical addresses store
object-valued fields without confusing them with private methods.
Closure state records the defining home object and lexical receiver.
Function metadata reuses the name and length rules for anonymous forms.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldValue
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)
open FunctionMetadata (ascii)
open Objects.ClassDefinition (Defined)

structure Capture where
  owner : ObjectId
  home : ObjectId
  self : ObjectId
  fn : Function

structure State where
  cls : Layout
  heap : World
  instanceId : Option ObjectId := none
  privateData : List (Classes.Address × V) := []
  closures : List (ObjectId × Capture) := []

def State.receiver (s : State) (stat : Bool) :=
  if stat then some s.cls.ctor else s.instanceId

def State.home (s : State) (stat : Bool) :=
  if stat then s.cls.ctor else s.cls.prototype

def State.closure (s : State) (id : ObjectId) := Classes.lookup id s.closures
def State.slot (s : State) (a : Classes.Address) := Classes.lookup a s.privateData

def State.insert (s : State) (a : Classes.Address) (v : V) : Option State :=
  match s.slot a with
  | some _ => none
  | none => some {s with privateData := (a,v)::s.privateData}

def Function.asMetadata (f : Function) : FunctionMetadata.FunctionValue :=
  ⟨if f.arrow then .arrow else .regular,none,f.params.map (fun name => ⟨name,none⟩),true⟩

def display (hidden : Bool) (label : String) := ascii ((if hidden then "#" else "") ++ label)

def Function.object (f : Function) (hidden : Bool) (label : String) : Object :=
  {f.asMetadata.slots (display hidden label) .data with
    prototype := some ObjectBox.Brand.function.prototype}

def capture (s : State) (stat : Bool) (self : ObjectId) (fn : Function) : Capture :=
  ⟨s.cls.ctor,s.home stat,self,fn⟩

def spawn (s : State) (stat hidden : Bool) (self : ObjectId) (name : String) (f : Function) :
    V × State :=
  let (id,h) := s.heap.allocate (f.object hidden name)
  (.object id,{s with heap := h,closures := (id,capture s stat self f)::s.closures})

def definePublic (s : State) (i : ObjectId) (name : String) (d : Descriptor) : Option State := do
  let t ← ClassBuild.define s.heap i (key name) d
  return {s with heap := t}

def Public (s : State) (i : ObjectId) (name : String) (d : Descriptor) (t : State) :=
  ∃ h, Defined s.heap i (key name) d h ∧ t = {s with heap := h}

variable {s t : State} {i : ObjectId} {name : String} {d : Descriptor}
  {a b : Classes.Address} {v : V}

theorem inserted_iff : s.insert a v = some t ↔
    s.slot a = none ∧ t = {s with privateData := (a,v)::s.privateData} := by
  constructor
  · intro ok
    rw [State.insert] at ok
    split at ok
    · cases ok
    · cases ok;exact ⟨by assumption,rfl⟩
  · rintro ⟨none,rfl⟩;rw [State.insert,none]

theorem inserted (ok : s.insert a v = some t) :
    t.heap = s.heap ∧ t.slot a = some v ∧ ∀ q, a ≠ q → t.slot q = s.slot q := by
  obtain ⟨_,rfl⟩ := inserted_iff.mp ok
  refine ⟨rfl,?_,?_⟩
  · unfold State.slot;rw [Classes.lookup,ite_eq_left rfl]
  · intro q ne
    unfold State.slot
    rw [Classes.lookup,ite_eq_right (Ne.symm ne)]

theorem public_iff : definePublic s i name d = some t ↔ Public s i name d t := by
  constructor
  · intro ok
    obtain ⟨_,defined,last⟩ := unpack ok
    cases last
    exact ⟨_,ClassBuild.define_iff.mp defined,rfl⟩
  · rintro ⟨_,defined,rfl⟩
    exact repack (ClassBuild.define_iff.mpr defined) rfl

theorem Public.kept (added : Public s i name d t) :
    (∃ o, t.heap.node i = some o ∧ o.own (key name) = some d) ∧
    (∀ q, t.slot q = s.slot q) ∧ ∀ id, t.closure id = s.closure id := by
  obtain ⟨_,defined,rfl⟩ := added
  exact ⟨defined.effect.1,fun _ => rfl,fun _ => rfl⟩

theorem function_arity (f : Function) : f.asMetadata.arity = f.params.length := by
  unfold Function.asMetadata FunctionMetadata.FunctionValue.arity
  induction f.params with
  | nil => rfl
  | cons name rest ih =>
    change Defaults.arity ((name::rest).map fun x => ⟨x,none⟩) = _
    rw [List.map_cons,Defaults.arity,List.length_cons]
    exact congrArg Nat.succ ih

theorem metadata (f : Function) (hidden : Bool) (name : String) :
    (f.object hidden name).own (key "name") =
      some (.data (.primitive (.text (display hidden name))) false false true) ∧
    (f.object hidden name).own (key "length") =
      some (.data (.primitive (.number (.ofNat f.params.length))) false false true) := by
  exact ⟨rfl,by rw [← function_arity];rfl⟩

theorem allocated (s : State) (stat hidden : Bool) (id : ObjectId) (name : String)
    (f : Function) :
    let (v,t) := spawn s stat hidden id name f
    ∃ fn, v = .object fn ∧ s.heap.node fn = none ∧
      t.heap.node fn = some (f.object hidden name) ∧
      t.closure fn = some (capture s stat id f) ∧
      ∀ a, t.slot a = s.slot a := by
  refine ⟨_,rfl,s.heap.allocate_fresh (f.object hidden name),s.heap.node_allocate _,?_,fun _ => rfl⟩
  unfold State.closure
  rw [Classes.lookup,ite_eq_left rfl]
end JsProof.Test262.ClassFieldValue

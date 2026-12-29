import Test262LiteralMethodSyntax
import Test262GeneratorMetaCreate

/-!
Create ordinary methods with explicit home objects and prototype links. This projection retains method, getter and setter identities independently of the property descriptor. Generator methods receive their own iterator prototype, without acquiring [[Construct]]. Helpers are generic in the heap payload and method code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralMethod
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open Objects.Properties (Fields Applied define_iff)

def globalId := 11
def asyncBase := 12
def asyncGenBase := 13
def asyncGenProto := 14
def promiseProto := 15

def fresh : Object := {prototype := some GeneratorMeta.objectProto}
def baseNodes := GeneratorMeta.intrinsicHeap.nodes ++ [fresh,
  {prototype := some GeneratorMeta.functionProto},
  {prototype := some GeneratorMeta.functionProto},fresh,fresh]

structure Closure (A : Type) where
  home : ObjectId
  kind : Kind
  strict : Bool
  arity : Nat
  body : A

abbrev Registry (A : Type) := List (ObjectId × Closure A)

def retrieve {A : Type} (id : ObjectId) : Registry A → Option (Closure A)
  | [] => none
  | (i,c)::cs => if i = id then some c else retrieve id cs

def Kind.fields (f : ObjectId) : Kind → Fields
  | .getter => ComputedAccess.accessor false true f
  | .setter => ComputedAccess.accessor true true f
  | _ => .full (.fresh (.object f))

def Kind.title (label : Text) : Kind → Text
  | .getter => ascii "get " ++ label
  | .setter => ascii "set " ++ label
  | _ => label

def Kind.parent : Kind → ObjectId
  | .generator => GeneratorMeta.generatorBase
  | .asyncMethod => asyncBase
  | .asyncGenerator => asyncGenBase
  | _ => GeneratorMeta.functionProto

def Kind.instanceBase : Kind → Option ObjectId
  | .generator => some GeneratorMeta.generatorProto
  | .asyncGenerator => some asyncGenProto
  | _ => none

def functionObject (k : Kind) (name : Text) (arity : Nat) (base : Option ObjectId) : Object :=
  {prototype := some k.parent,
   properties := [GeneratorMeta.hidden "length" (num arity),
       GeneratorMeta.hidden "name" (.primitive (.text (k.title name)))] ++
      (match base with
       | some id => [GeneratorMeta.link id true]
       | none => [])}

variable {S A : Type}

def put (h : Heap S) (id : ObjectId) (key : Key) (d : Fields) : Option (Heap S) := do
  let before ← h.node id
  let after ← Objects.Properties.define before key d
  pure (h.setNode id after)

def Defined (h : Heap S) (id : ObjectId) (key : Key) (d : Fields) (t : Heap S) :=
  ∃ before after, h.node id = some before ∧ Applied before key d after ∧ h.setNode id after = t

theorem put_iff {h t : Heap S} {id k d} : put h id k d = some t ↔ Defined h id k d t := by
  constructor
  · intro ok
    obtain ⟨a,node,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨b,defined,ok⟩ := GeneratorMeta.unpack ok
    cases ok
    exact ⟨a,b,node,define_iff.mp defined,rfl⟩
  · rintro ⟨a,b,node,defined,rfl⟩
    exact GeneratorMeta.repack node (GeneratorMeta.repack (define_iff.mpr defined) rfl)

theorem Defined.applied {h t : Heap S} {id k d} (ok : Defined h id k d t) :
    ∃ a b, h.node id = some a ∧ Applied a k d b ∧ t.node id = some b ∧ t.extra = h.extra := by
  obtain ⟨a,b,node,applied,rfl⟩ := ok
  exact ⟨a,b,node,applied,Heap.node_setNode node _,rfl⟩

def data (h : Heap S) (id : ObjectId) (k : Key) (v : V) :=
  put h id k (.full (.fresh v))

def own (h : Heap S) (id : ObjectId) (k : Key) : Option Descriptor := do
  (← h.node id).own k

def value (h : Heap S) (id : ObjectId) (k : Key) : Option V := do
  let .data v .. ← own h id k | none
  pure v

def reserve (h : Heap S) (label : Text) (arity : Nat) (k : Kind) : ObjectId × Heap S :=
  match k.instanceBase with
  | none => h.allocate (functionObject k label arity none)
  | some base =>
    let (id,t) := h.allocate {prototype := some base}
    t.allocate (functionObject k label arity (some id))

def install (h : Heap S) (name : Text) (c : Closure A) : Option (ObjectId × Heap S) := do
  let (f,t) := reserve h name c.arity c.kind
  pure (f,← put t c.home (.string name) (c.kind.fields f))

theorem install_iff {h t : Heap S} {name f} {c : Closure A} :
    install h name c = some (f,t) ↔
      ∃ u, reserve h name c.arity c.kind = (f,u) ∧
      Defined u c.home (.string name) (c.kind.fields f) t := by
  unfold install
  cases result : reserve h name c.arity c.kind with
  | mk id u =>
    constructor
    · intro ok
      obtain ⟨t,defined,ok⟩ := GeneratorMeta.unpack ok
      cases ok
      exact ⟨_,rfl,put_iff.mp defined⟩
    · rintro ⟨v,eq,defined⟩
      cases eq
      exact GeneratorMeta.repack (put_iff.mpr defined) rfl

def refer (h : Heap S) (id : ObjectId) (name : Text) (k : Kind) : Option ObjectId := do
  let d ← own h id (.string name)
  match k,d with
  | .setter,.accessor _ (some fn) .. => pure fn
  | .getter,.accessor (some fn) .. => pure fn
  | .setter,_ | .getter,_ => none
  | _,.data (.object fn) .. => pure fn
  | _,_ => none

theorem registered {id : ObjectId} (r : Registry A) (c : Closure A) :
    retrieve id ((id,c)::r) = some c := by rw [retrieve,ite_eq_left rfl]

theorem retained {i j : ObjectId} (r : Registry A) (c : Closure A) (ne : i ≠ j) :
    retrieve j ((i,c)::r) = retrieve j r := by rw [retrieve,ite_eq_right ne]

end JsProof.Test262.LiteralMethod

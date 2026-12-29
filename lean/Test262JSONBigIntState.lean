import Test262JSONStringify
import Test262BigIntMethodCall
import ObjectDefineProperty
import ObjectBoxing

/-! The current and foreign realms each own an Object prototype,
a BigInt prototype and the original toString. Use one heap for
cross-realm references. Only BigInt objects carry the private slot. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONBigInt
open Objects
open Values (Text Number)
open GeneratorMeta (V ascii)
open Objects.Assign (bind_some_iff)
open BigIntMethod (Origin)

inductive Hook where
  | display
  | strictGetter
  | mark (before : Nat) (answer : Int)
  deriving Repr, Lean.ToExpr

structure Slot where
  id : ObjectId
  origin : Origin
  value : Int

inductive Event where
  | getter (receiver : V)
  | method (receiver : V) (key : Text)
  | dispatch (holder : V) (key : Text) (value : V)

structure Info where
  slots : List Slot := []
  hooks : List (ObjectId × Hook) := []
  captures : List (ObjectId × V) := []
  locals : List (String × V) := []
  events : List Event := []
  counter : Option Nat := none

abbrev State := Heap Info

def objectProto : Origin → ObjectId
  | .current => 0
  | .foreign => 1

def proto : Origin → ObjectId
  | .current => 2
  | .foreign => 3

def formatter : Origin → ObjectId
  | .current => 4
  | .foreign => 5

def textKey : Key := .string (ascii "toString")

def prototype (whereFrom : Origin) : Object :=
  (Reviver.fresh (objectProto whereFrom)).put textKey
    (.data (.object (formatter whereFrom)) true false true)

def initial : State :=
  ⟨[{}, {}, prototype .current, prototype .foreign, Reviver.fresh 0, Reviver.fresh 1],{}⟩

def slot (s : State) (id : ObjectId) : Option Slot :=
  s.extra.slots.find? fun e => decide (e.id = id)

def remember (origin : Origin) (f : Info) (id : ObjectId) : V → Info
  | .primitive (.big z) => {f with slots := ⟨id,origin,z⟩ :: f.slots}
  | _ => f

def realm (origin : Origin) : Boxing.Realm Info :=
  ⟨objectProto origin,fun _ => some (proto origin),remember origin⟩

def box (origin : Origin) (s : State) (z : Int) : ObjectId × State :=
  let (id,t) := s.allocate (Reviver.fresh (proto origin))
  (id,{t with extra := remember origin t.extra id (.primitive (.big z))})

theorem boxed (s : State) (origin : Origin) (z : Int) :
    let (id,t) := box origin s z
    Boxing.Executes (realm origin) s .call (.primitive (.big z)) ⟨.normal id,t,[.box (.primitive (.big z)) (.normal id)]⟩ ∧
    t.node id = some (Reviver.fresh (proto origin)) ∧
    slot t id = some ⟨id,origin,z⟩ ∧
    ∀ j o, s.node j = some o → t.node j = some o := by
  dsimp only [box]
  refine ⟨Boxing.run_iff.mp ?_,Heap.node_allocate _ _,?_,?_⟩
  · rfl
  · dsimp only [slot,remember]
    rw [List.find?_cons,decide_eq_true (Eq.refl _)]
  · intro j o old
    exact Heap.allocate_preserves old _

def bindThis (strict : Bool) (s : State) : V → Option (V × State)
  | .object i => some (.object i,s)
  | .primitive (.big z) =>
    if strict then some (.primitive (.big z),s)
    else
      let (i,t) := box .current s z
      some (.object i,t)
  | _ => none

theorem non_strict_box (s : State) (z : Int) :
    ∃ i t, bindThis false s (.primitive (.big z)) = some (.object i,t) ∧
      slot t i = some ⟨i,.current,z⟩ :=
  ⟨_,_,rfl,(boxed s .current z).2.2.1⟩

theorem strict_primitive (s : State) (z : Int) :
    bindThis true s (.primitive (.big z)) = some (.primitive (.big z),s) := rfl

theorem boxed_receiver (strict : Bool) (s : State) (i : ObjectId) :
    bindThis strict s (.object i) = some (.object i,s) := rfl

end JsProof.Test262.JSONBigInt

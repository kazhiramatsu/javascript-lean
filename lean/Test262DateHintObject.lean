import ObjectDateHint
import Test262DateHintRealm

/-!
Own valueOf and toString properties. A data function increments its
captured variable when called. An accessor increments it when read.
A returned object is fresh, so a fallback runs on the extended heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateHint
open Objects Objects.Dates
open Values (Text)
open GeneratorMeta (V key)

inductive Cell where
  | absentMethod
  | getter (name : String)
  | method (name : String) (answer : Option Text)
  deriving Lean.ToExpr

structure Literal where
  valueOf : Cell
  toString : Cell
  deriving Lean.ToExpr

def receiver : ObjectId := 11
def valueFn : ObjectId := 12
def stringFn : ObjectId := 13

def Cell.descriptor (id : ObjectId) : Cell → Descriptor
  | .absentMethod => .fresh (.primitive .null)
  | .getter _ => .accessor (some id) none true true
  | .method .. => .fresh (.object id)

def literal (l : Literal) : Object :=
  {prototype := some DateHintRealm.realm.objectProto,properties := [
    (Conversion.valueOfKey,l.valueOf.descriptor valueFn),
    (Conversion.toStringKey,l.toString.descriptor stringFn)]}

def Literal.body (l : Literal) (id : ObjectId) : Option Cell :=
  if id = valueFn then some l.valueOf else if id = stringFn then some l.toString else none

inductive Effect where
  | get | call

structure Event where
  id : ObjectId
  action : Effect
  binding : String

abbrev Store := Heap (List Event)

def start (l : Literal) := DateHintRealm.world ([] : List Event)
  [literal l,DateHintRealm.fn,DateHintRealm.fn]

structure Installed (l : Literal) : Prop where
  date : DateHintRealm.Ready (start l)
  fresh : (start l).internal receiver = none
  first : IntrinsicOwn.HasSlot (start l).heap receiver Conversion.valueOfKey
    (l.valueOf.descriptor valueFn)
  second : IntrinsicOwn.HasSlot (start l).heap receiver Conversion.toStringKey
    (l.toString.descriptor stringFn)
  different : valueFn ≠ stringFn

theorem installed (l : Literal) : Installed l :=
  ⟨DateHintRealm.ready _ _,rfl,⟨literal l,rfl,rfl⟩,⟨literal l,rfl,rfl⟩,by decide⟩

def bump (h : Store) (i : ObjectId) (k : Effect) (x : String) :=
  {h with extra := h.extra ++ [Event.mk i k x]}

def getField (l : Literal) : Calls (List Event) := fun i self args h =>
  if self = .object receiver ∧ args = [] then
    match l.body i with
    | some (.getter name) => (.normal .undef,bump h i .get name)
    | _ => (.typeError,h)
  else (.typeError,h)

def callable (l : Literal) : V → Bool
  | .object i => match l.body i with
    | some (.method ..) => true
    | _ => false
  | _ => false

def reply (h : Store) : Option Text → Outcome (List Event) V
  | some answer => (.normal (.primitive (.text answer)),h)
  | none =>
    let (i,t) := h.allocate {prototype := some DateHintRealm.realm.objectProto}
    (.normal (.object i),t)

def invoke (l : Literal) (h : Store) (method self : V) (args : List V) :
    Option (Outcome (List Event) V) := do
  let .object i := method | none
  guard (decide (self = .object receiver ∧ args = []))
  let some (.method name result) := l.body i | none
  return reply (bump h i .call name) result

def operations (l : Literal) : Conversion.Operations (List Event) where
  get h i k := get (getField l) h i k (.object i) 1
  callable _ := callable l
  call := invoke l

theorem read_iff {l : Literal} {h t : Store} {k v} :
    (operations l).get h receiver k = some (v,t) ↔
      Get (getField l) h receiver k (.object receiver) 1 (v,t) := get_iff.symm

theorem invoked {l : Literal} {h : Store} {method self args out}
    (ok : (operations l).call h method self args = some out) :
    self = .object receiver ∧ args = [] ∧ ∃ i name answer,
      method = .object i ∧ l.body i = some (.method name answer) ∧
      out = reply (bump h i .call name) answer := by
  change invoke l h method self args = some out at ok
  cases method with
  | object i =>
    unfold invoke at ok
    dsimp only at ok
    obtain ⟨_,g,ok⟩ := Assign.bind_some_iff.mp ok
    have same : self = .object receiver ∧ args = [] := of_decide_eq_true (GeneratorMeta.guarded g)
    cases body : l.body i with
    | none => rw [body] at ok; cases ok
    | some cell =>
      rw [body] at ok
      cases cell with
      | method x v => exact ⟨same.1,same.2,i,x,v,rfl,body,(Option.some.inj ok).symm⟩
      | _ => cases ok
  | _ => cases ok

theorem accessed {l : Literal} {h : Store} {i name} (active : l.body i = some (.getter name)) :
    getField l i (.object receiver) [] h = (.normal .undef,bump h i .get name) := by
  rw [getField,ite_eq_left ⟨rfl,rfl⟩,active]

theorem fresh (h : Store) : ∃ i t, reply h none = (.normal (.object i),t) ∧
    h.node i = none ∧ t.node i = some {prototype := some DateHintRealm.realm.objectProto} ∧
    t.extra = h.extra :=
  ⟨_,_,rfl,h.allocate_fresh {prototype := some DateHintRealm.realm.objectProto},
    h.node_allocate {prototype := some DateHintRealm.realm.objectProto},rfl⟩

end JsProof.Test262.DateHint

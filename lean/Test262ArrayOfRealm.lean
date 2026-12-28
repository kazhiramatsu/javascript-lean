import Test262ArrayOfRead
import ObjectArrayDescriptor
import Test262IntrinsicOwnMaterialize

/-!
A clean Script realm for the admitted calls. Distinct T1 and T2
constructors have distinct prototypes. The projected bound cosine
shares the target's lack of [[Construct]] (§10.4.1.3). A setter
installed on Array.prototype changes that array's own length.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOf
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open IteratorBuild.Read (small expected equal instanceOf)
open IteratorCopy.Read (endAssertion endObject define)
open Assign (lengthKey indexKey)
open ArrayOf (Site Ops End)
open Assignment.Closing (Hooks)
open IteratorBuild (plain customInstance constructor inherited)
open IteratorBuild.Id (root arrayProto customProto objectCtor arrayCtor ctor)
open Compound.ArithmeticNumber (sum)

set_option exponentiation.threshold 4096

def secondProto := 6
def secondCtor := 7
def cosineId := 8
def boundCosineId := 9
def errorProto := 10
def trapId := 11
def poisonId := 12
def lengthId := 13
def recordId := 14
def mathId := 15
def methodId := 16
def globalId := 17

structure Handler where
  proxy : ObjectId
  target : ObjectId
  handler : ObjectId

structure State where
  hits : Number := .ofNat 0
  observed : V := .undef
  receiver : V := .undef
  raised : Option (Site × ObjectId) := none
  proxy : Option Handler := none
  bad : Bool := false

abbrev Memory := Heap State

def Builder.ctor : Builder → V
  | .array => .object arrayCtor
  | .cosine => .object cosineId
  | .boundCosine => .object boundCosineId
  | .missing => .undef
  | .fixed => .object secondCtor
  | _ => .object IteratorBuild.Id.ctor

def Builder.proto : Builder → ObjectId
  | .array | .missing | .cosine | .boundCosine => arrayProto
  | .fixed => secondProto
  | _ => customProto

def Builder.isArray (b : Builder) := decide (b.proto = arrayProto)

def Builder.instanceCtor (b : Builder) :=
  if b.isArray then arrayCtor else if b = .fixed then secondCtor else IteratorBuild.Id.ctor

def isConstructor (_ : Memory) : V → Bool
  | .object i =>
    let target := if i = boundCosineId then cosineId else i
    decide (target = arrayCtor ∨ target = ctor ∨ target = secondCtor)
  | _ => false

def intrinsic := (constructor arrayProto).put (key "of") (.data (.object methodId) true false true)

def math := plain.put (key "cos") (.data (.object cosineId) true false true)
def global := (plain.put (key "Array") (.data (.object arrayCtor) true false true)).put
  (key "Math") (.data (.object mathId) true false true)

def initial : Memory :=
  let arr := inherited (Arrays.build (some root) 0 []) arrayCtor
  let other := plain.put (key "prototype") (.data (.object secondProto) true false false)
  ⟨[inherited {} objectCtor,arr,inherited plain ctor,constructor root,intrinsic,
    constructor customProto,inherited plain secondCtor,other,plain,plain,plain,
    plain,plain,plain,plain,math,plain,global],{}⟩

theorem selected (call : Calls State) :
    Get call initial globalId (key "Array") (.object globalId) 1 (.normal (.object arrayCtor),initial) ∧
    Get call initial arrayCtor (key "of") (.object arrayCtor) 1 (.normal (.object methodId),initial) ∧
    Get call initial globalId (key "Math") (.object globalId) 1 (.normal (.object mathId),initial) ∧
    Get call initial mathId (key "cos") (.object mathId) 1 (.normal (.object cosineId),initial) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem bound_target (h : Memory) :
    isConstructor h (.object boundCosineId) = isConstructor h (.object cosineId) ∧
    isConstructor h (.object cosineId) = false := ⟨rfl,rfl⟩

def poison : Properties.Fields := {setter:=some (some poisonId)}

def install (h : Memory) (i : ObjectId) : Option Memory := do
  let o ← h.node i
  if i = arrayProto then
    let (n,w) ← Arrays.lengthOf o
    return h.setNode i (← Arrays.element o n w (indexKey 0) poison)
  guard (i = customProto)
  return h.setNode i (← Properties.define o (indexKey 0) poison)

def Trial.prepare (p : Trial) (h : Memory) : Option Memory := do
  guard (!h.extra.bad && h.extra.raised.isNone)
  if p.poison then install h p.builder.proto else return h

theorem inherited_setter :
    let old := inherited (Arrays.build (some root) 0 []) arrayCtor
    let new := Arrays.withLength (old.put (indexKey 0)
      (.accessor none (some poisonId) false false)) 1 true
    Arrays.Element old 0 true (indexKey 0) poison new ∧
      install initial arrayProto = some (initial.setNode arrayProto new) ∧
      new.own lengthKey = some (Arrays.lengthDesc 1 true) ∧
      new.own (indexKey 0) = some (.accessor none (some poisonId) false false) :=
  ⟨Arrays.element_iff.mp rfl,rfl,rfl,rfl⟩

def thrown {α : Type} (phase : Site) (h : Memory) : Outcome State α :=
  let (e,t) := h.allocate {prototype:=some errorProto}
  (.throwValue (.object e),{t with extra:={t.extra with raised:=some (phase,e)}})

theorem fresh_error (phase : Site) (h : Memory) (α : Type) :
    ∃ e t, thrown (α:=α) phase h = (.throwValue (.object e),t) ∧
      h.node e = none ∧ t.node e = some {prototype:=some errorProto} ∧
      t.extra.raised = some (phase,e) :=
  ⟨_,_,rfl,h.allocate_fresh {prototype:=some errorProto},h.node_allocate {prototype:=some errorProto},rfl⟩

def note (h : Memory) (self n : V) : Option Memory := do
  let hits ← sum h.extra.hits (.ofNat 1)
  return {h with extra:={h.extra with hits,observed:=n,receiver:=self}}

def invalid (h : Memory) : Outcome State V :=
  (.typeError,{h with extra:={h.extra with bad:=true}})

def call : Calls State := fun fn self args h =>
  if fn = lengthId then thrown .length h
  else if fn = poisonId then thrown (.index 0) h
  else if fn = recordId then
    match args with
    | [n] =>
      match note h self n with
      | some t => (.normal .undef,t)
      | none => invalid h
    | _ => invalid h
  else invalid h

def hooks : Hooks State where
  call := call
  callable _ f := decide (f = lengthId ∨ f = poisonId ∨ f = recordId ∨ f = trapId)

theorem recorded {h t self n} (ok : call recordId self [n] h = (.normal .undef,t)) :
    sum h.extra.hits (.ofNat 1) = some t.extra.hits ∧ t.extra.observed = n ∧
      t.extra.receiver = self ∧ t.nodes = h.nodes := by
  change (match note h self n with
      | some u => (Objects.Completion.normal Value.undef,u)
      | none => invalid h) = _ at ok
  cases hit : note h self n with
  | none => rw [hit] at ok;cases ok
  | some u =>
    rw [hit] at ok
    cases ok
    obtain ⟨v,added,done⟩ := unpack hit
    cases done
    exact ⟨added,rfl,rfl,rfl⟩
end JsProof.Test262.ArrayOf

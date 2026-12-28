import ObjectIntl
import Test262IntlGetter
import Test262TemporalBuiltinSyntax
import Test262SymbolIdentity
import ObjectArrayCreate
import ObjectArrayIteratorBody

/-!
The signature and the first algorithm steps are both checked. An
accessor lookup materializes the descriptor object rather than invoking
its get function. The holder, constructor and method have distinct
identities. The excluded legacy entries may unwrap a different receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlBrand
open Objects
open GeneratorMeta (key ascii num flag str V)
open IntrinsicOwn (HasSlot Reads)

structure Site where
  owner : String
  name : String
  getter : Bool
  guarded : Bool
  deriving Repr, Lean.ToExpr

def Site.appears (s : Site) : Bool :=
  if s.getter then TemporalGetter.registered s.name (IntlAPI.getters s.owner)
  else TemporalBuiltin.attached (IntlAPI.methods s.owner) ["Intl",s.owner,"prototype"] s.name

def Site.admitted (s : Site) : Bool :=
  s.appears && TemporalGetter.registered s.name (IntlAPI.immediate s.owner) &&
    (if s.name = "caseFirst" ∨ s.name = "numeric" then s.guarded else true)

def Site.Listed (s : Site) : Prop :=
  (if s.getter then s.name ∈ IntlAPI.getters s.owner
   else ∃ m, m ∈ IntlAPI.methods s.owner ∧ m.owner = ["Intl",s.owner,"prototype"] ∧
     m.key = s.name) ∧
  s.name ∈ IntlAPI.immediate s.owner ∧ (s.name = "caseFirst" ∨ s.name = "numeric" → s.guarded = true)

theorem listed {s : Site} (ok : s.admitted = true) : s.Listed := by
  rw [Site.admitted,Bool.and_eq_true,Bool.and_eq_true,Site.appears] at ok
  refine ⟨?_,TemporalGetter.member ok.1.2,fun c => by simpa only [c,ite_true] using ok.2⟩
  have found := ok.1.1
  cases g : s.getter with
  | true => rw [g] at found; exact TemporalGetter.member found
  | false => rw [g] at found; exact TemporalBuiltin.selected found

def Site.binding (s : Site) := if s.getter then "propdesc" else s.name

def Site.field (s : Site) (g : ObjectId) : Descriptor :=
  if s.getter then TemporalGetter.field g else .data (.object g) true false true

structure Realm where
  root : ObjectId
  ctor : ObjectId
  holder : ObjectId
  function : ObjectId
  objectProto : ObjectId
  calls : IntrinsicType.Callability

variable {S : Type} {r : Realm} {s : Site} {h : Heap S}

structure Live (r : Realm) (s : Site) (h : Heap S) : Prop where
  first : HasSlot h r.root (key s.owner) (.data (.object r.ctor) true false true)
  second : HasSlot h r.ctor (key "prototype") (.data (.object r.holder) false false false)
  slot : HasSlot h r.holder (key s.name) (s.field r.function)
  callable : r.calls r.function = true

def Capture (strict : Bool) (r : Realm) (s : Site) (h t : Heap S) : Prop :=
  if s.getter then
    ∃ j, IntrinsicOwn.getOwnDescriptor h r.holder r.objectProto (key s.name) =
      some (.normal (.object j),t) ∧
      IntrinsicOwn.Fresh h t r.objectProto j (TemporalGetter.field r.function) ∧
      IntlGetter.Constant strict {} (key "propdesc") (.object j) ∧
      IntlGetter.Form.ifGetter.enters (.object j) = true ∧
      Reads t j IntrinsicOwn.Part.getter.key (.object r.function)
  else
    Reads h r.holder (key s.name) (.object r.function) ∧
      IntlGetter.Constant strict {} (key s.name) (.object r.function) ∧ t = h

def Resolved (strict : Bool) (r : Realm) (s : Site) (h t : Heap S) : Prop :=
  Reads h r.root (key s.owner) (.object r.ctor) ∧
  Reads h r.ctor (key "prototype") (.object r.holder) ∧
  Capture strict r s h t ∧ IntrinsicType.typeOf r.calls (.object r.function) = str "function"

def prepare (r : Realm) (s : Site) (h : Heap S) : Heap S :=
  if s.getter then (h.allocate (IntrinsicOwn.materialize r.objectProto
    (TemporalGetter.field r.function))).2 else h

theorem resolves (strict : Bool) (live : Live r s h) :
    Resolved strict r s h (prepare r s h) := by
  refine ⟨IntrinsicOwn.HasSlot.read live.first,IntrinsicOwn.HasSlot.read live.second,?_,
    by simp only [IntrinsicType.typeOf,live.callable,ite_true]⟩
  obtain ⟨o,node,hit⟩ := live.slot
  unfold Capture prepare
  rw [Site.field] at hit
  cases test : s.getter with
  | false =>
    rw [test] at hit
    exact ⟨IntrinsicOwn.reads node hit,IntlGetter.constant ..,rfl⟩
  | true =>
    rw [test] at hit
    have fresh := IntrinsicOwn.created h r.objectProto (TemporalGetter.field r.function)
    refine ⟨_,?_,fresh,IntlGetter.constant ..,IntlGetter.enters ..,fresh.read rfl⟩
    rw [IntrinsicOwn.getOwnDescriptor,node]
    change some (IntrinsicOwn.fromDescriptor h r.objectProto (o.own (key s.name))) = _
    rw [hit]; rfl

theorem skips (strict : Bool) (conditional : s.guarded = true)
    {o : Object} (node : h.node r.holder = some o) (absent : o.own (key s.name) = none) :
    s.guarded = true ∧ IntrinsicOwn.getOwnDescriptor h r.holder r.objectProto (key s.name) =
      some (.normal .undef,h) ∧ IntlGetter.Constant strict {} (key "propdesc") .undef ∧
      IntlGetter.Form.ifGetter.enters .undef = false :=
  ⟨conditional,IntrinsicOwn.missing node absent,IntlGetter.constant ..,rfl⟩

end JsProof.Test262.IntlBrand

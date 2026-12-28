import Test262IteratorBuildRealm

/-!
Get the constructor's actual prototype, allocate this and bind the
arguments object. The fixed field starts non-writable and configurable.
Creation of a fresh data property can change all its attributes.
The strict final Set is separate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuild
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)

def readonly (seed : Nat) :=
  Descriptor.data (ArrayFrom.index seed) false false true

def seeded (seed : Nat) :=
  Properties.define customInstance (indexKey 0) (.full (readonly seed))

def custom (p : Program) (h : Memory) (size : Option Nat) :
    Option (Outcome State ObjectId) := do
  let proto ← Indexed.read h Id.ctor (key "prototype")
  guard (decide (proto = .object Id.customProto))
  let (i,t) := h.allocate customInstance
  let (a,u) := t.allocate (ArrayCallback.argumentRecord Id.root (ArrayFrom.args size))
  match p with
  | .forward .. =>
    let (.normal _,z) ← strictSet (invoke p) u i (key "args") (.object a) (.object i)
      u.nodes.length | none
    return (.normal i,z)
  | .custom _ delta .. =>
    let count ← Compound.ArithmeticNumber.sum u.extra.count delta
    return (.normal i,{u with extra:={u.extra with count,thisVal:=.object i,args:=some a}})
  | .replace _ seed .. =>
    return (.normal i,u.setNode i (← seeded seed))
  | _ => none

def construct (p : Program) (h : Memory) (c : V) (size : Option Nat) :
    Option (Outcome State ObjectId) := do
  if c = .primitive .null then
    guard size.isNone
    ArrayFrom.arrayTarget Id.arrayProto h none
  else if c = .object Id.objectCtor then
    guard size.isNone
    let (i,t) := h.allocate plain
    return (.normal i,t)
  else
    guard (decide (c = .object Id.ctor))
    custom p h size

def Program.arrayResult : Program → Bool
  | .fallback _ => true
  | _ => false

def ops (p : Program) : ArrayFrom.Ops State where
  hooks := hooks p
  length := ArrayFrom.lengthOf (hooks p)
  construct := construct p
  define := if p.arrayResult then ArrayFrom.arrayDefine else ArrayFrom.ordinaryDefine
  finish := if p.arrayResult then ArrayFrom.arrayLength else ArrayFrom.ordinaryLength (hooks p)

theorem configurable (seed : Nat) :
    Properties.Applied customInstance (indexKey 0) (.full (readonly seed))
      (customInstance.put (indexKey 0) (readonly seed)) :=
  Properties.define_iff.mp rfl

theorem replaced (seed : Nat) (x : V) :
    let o := customInstance.put (indexKey 0) (readonly seed)
    Properties.Applied o (indexKey 0) (.full (.fresh x)) (o.put (indexKey 0) (.fresh x)) := by
  apply Properties.define_iff.mp
  unfold Properties.define
  rw [Object.own_put]
  change some (Properties.install _ _ (.fresh x)) = _
  unfold Properties.install
  rw [Object.own_put]
  have diff : some (readonly seed) ≠ some (.fresh x) := by intro bad;cases bad
  rw [ite_eq_right diff]

theorem constructor_arity (n : Nat) :
    let iterable := ArrayCallback.argumentRecord Id.root (ArrayFrom.args none)
    let arrayLike := ArrayCallback.argumentRecord Id.root (ArrayFrom.args (some n))
    iterable.own lengthKey = some (.data (ArrayFrom.index 0) true false true) ∧
    iterable.own (indexKey 0) = none ∧
    arrayLike.own lengthKey = some (.data (ArrayFrom.index 1) true false true) ∧
    arrayLike.own (indexKey 0) = some (.fresh (ArrayFrom.index n)) := ⟨rfl,rfl,rfl,rfl⟩

theorem default_ctor (length : Datum) (h : Memory) :
    construct (.fallback length) h (.primitive .null) none =
      some (.normal h.nodes.length,(h.allocate (array 0)).2) := rfl

theorem ordinary_ctor (h : Memory) :
    construct .emptyObject h (.object Id.objectCtor) none =
      some (.normal h.nodes.length,(h.allocate plain).2) := rfl
end JsProof.Test262.IteratorBuild

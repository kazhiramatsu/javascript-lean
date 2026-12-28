import Test262IteratorConcatArraysCollect
import ObjectArrayConcat

/-!
Ordinary same-realm arrays, without constructor or species overrides.
The two argument spreads are independent. The comparison array goes
through ArrayConcat.invoke, including the spread symbol lookup,
LengthOfArrayLike, the ordered copy, and the final length write.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatArrays
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)
open IteratorConcat (Session installed begin ask)
open IteratorInner.ValuesPath (atNat beginAt actions)
open IteratorTrace (arrayProto arrayObject valuesFn)

def ctor := IteratorConcat.initial.nodes.length
def arrayConcat := ctor + 1
def pushId := ctor + 2

def initial : Memory :=
  let h := IteratorConcat.initial
  let o := (arrayObject.put (key "constructor") (hidden ctor)).put (key "concat") (hidden arrayConcat)
  let h := h.setNode arrayProto (o.put (key "push") (hidden pushId))
  {h with nodes := h.nodes ++ [IteratorPlan.ctorObject arrayProto (some IteratorShape.functionProto),
    func,func]}

def array (h : Memory) (xs : List V) : Option (ObjectId × Memory) := do
  let obj ← Arrays.literal (some arrayProto) (xs.map some)
  return h.allocate obj

def literal (h : Memory) (xs : List Datum) := array h (xs.map Value.primitive)

def many : Memory → List (List Datum) → Option (List V × Memory)
  | h,[] => some ([],h)
  | h,xs::xss => do
    let (i,t) ← literal h xs
    let (vs,u) ← many t xss
    return (.object i::vs,u)

def arrayOf (h : Memory) (i : ObjectId) : Option Bool := do
  let o ← h.node i
  return decide (o.prototype = some arrayProto)

def create (h : Memory) (n : Nat) : Option (Outcome Cell ObjectId) := do
  guard (n == 0)
  let (i,t) := h.allocate IteratorStream.fresh
  return (.normal i,t)

def allocate (h : Memory) (i : ObjectId) (n : Nat) : Option (Outcome Cell ObjectId) := do
  guard (← arrayOf h i)
  guard (decide (staticRead h i (key "constructor") = some (.object ctor)))
  create h n

def edit : ArrayEdit.Ops Cell where
  base := ArraySearch.ordinary (core actions).call (fun _ _ => none) (fun h v => do
    let .primitive (.number n) := v | none
    return (.normal (ArraySearch.truncate n),h))
  allocate := allocate
  create h i n v := do return (.normal (),← Iteration.Collect.put h i n v)
  put h i k v := do
    guard (decide (k = Assign.lengthKey))
    let .primitive (.number n) := v | none
    return (.normal (),← Iteration.Collect.finish h i (← atNat n))
  erase := fun _ _ _ => none

def concatOps : ArrayConcat.Ops Cell :=
  ⟨⟨edit,create,fun h => (.undef,(stuck h).2)⟩,Symbols.Constant.isConcatSpreadable.id,
    fun h i => do return (.normal (← arrayOf h i),h)⟩

def source (xs : List (List Datum)) : Option (ObjectId × Memory) := do
  let (args,t) ← many initial xs
  array t args

def concatenate (h : Memory) (target : ObjectId) : Option (ObjectId × Memory) := do
  let (i,t) := h.allocate IteratorStream.fresh
  guard (decide (staticRead t i (key "concat") = some (.object arrayConcat)))
  let (args,u) ← spread (core actions) t target
  let (.normal (.object value),z) ← ArrayConcat.invoke concatOps u (.object i) args 32 | none
  guard (!(data z).invalid)
  return (value,z)

theorem concatenated {h target value z} (ok : concatenate h target = some (value,z)) :
    ∃ i t args u work, h.allocate IteratorStream.fresh = (i,t) ∧
      Get (core actions).call t i (key "concat") (.object i) t.nodes.length
        (.normal (.object arrayConcat),t) ∧
      Spread.Expands (ops (core actions) target) t ⟨.exhausted,u,args⟩ ∧
      ArrayConcat.Executes concatOps u (.object i) args (.normal (.object value),z) work ∧
      work ≤ 32 ∧ (data z).invalid = false := by
  obtain ⟨_,slot,rest⟩ := unpack ok
  obtain ⟨⟨args,u⟩,expandedArgs,rest⟩ := unpack rest
  obtain ⟨⟨exit,t⟩,ran,rest⟩ := unpack rest
  cases exit with
  | normal v =>
    cases v with
    | object i =>
      obtain ⟨_,valid,eq⟩ := unpack rest
      cases eq
      obtain ⟨work,done,le⟩ := ArrayConcat.invoke_iff.mp ran
      exact ⟨_,_,_,_,_,rfl,IteratorPlan.static_get (of_decide_eq_true (guarded slot)) _,
        (expanded expandedArgs).1,done,le,IteratorTrace.false_of_guard valid⟩
    | _ => cases rest
  | _ => cases rest

def setup : Input → Option (Session × ObjectId × Memory)
  | .one xs => do
    let (i,h) ← literal initial xs
    let (s,t) ← begin actions h [.object i]
    return (s,i,t)
  | .many xs => do
    let (target,h) ← source xs
    guard (installed h)
    let (vs,u) ← spread (core actions) h target
    let (s,t) ← begin actions u vs
    let (i,z) ← concatenate t target
    return (s,i,z)

theorem separate {xs s i z} (ok : setup (.many xs) = some (s,i,z)) :
    ∃ target h vs u t, source xs = some (target,h) ∧
      Spread.Expands (ops (core actions) target) h ⟨.exhausted,u,vs⟩ ∧
      begin actions u vs = some (s,t) ∧ concatenate t target = some (i,z) := by
  obtain ⟨⟨target,h⟩,first,rest⟩ := unpack ok
  obtain ⟨_,_,rest⟩ := unpack rest
  obtain ⟨⟨vs,u⟩,args,rest⟩ := unpack rest
  obtain ⟨⟨session,t⟩,began,rest⟩ := unpack rest
  obtain ⟨⟨a,v⟩,joined,eq⟩ := unpack rest
  cases eq
  exact ⟨_,_,_,_,_,first,(expanded args).1,began,joined⟩
end JsProof.Test262.IteratorConcatArrays

import Test262IteratorBoxDriver

/-!
ECMA-262 (2025) §23.1.5.1 value iteration over dense ordinary arrays.
Keep the array identity, read its length at each non-completed step
and preserve object and symbol identities. A cursor is the index to
use on the next request, or an empty sequence after completion.
These heap captures use private keys excluded by the source grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorInner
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

def privateKey (id : ObjectId) : String := String.ofList ('#'::Nat.toDigits 10 id)

def remember (h : Memory) (owner : ObjectId) (v : V) : Option Memory := do
  guard (localValue h (privateKey owner)).isNone
  return setLocal h (privateKey owner) false v

theorem remembered {h owner v z} (ok : remember h owner v = some z) :
    localValue h (privateKey owner) = none ∧ localValue z (privateKey owner) = some v := by
  obtain ⟨_,yes,eq⟩ := unpack ok
  cases eq
  refine ⟨Option.isNone_iff_eq_none.mp (guarded yes),?_⟩
  change (do let (_,v) ← ((privateKey owner,false,v)::(data h).locals).lookup (privateKey owner)
             return v) = some v
  have same : (privateKey owner == privateKey owner) = true := decide_eq_true rfl
  rw [List.lookup_cons,same]
  rfl

def extend (first fallback : Actions) : Actions :=
  ⟨fun h id => first.known h id || fallback.known h id,
    fun id self args h =>
      if first.known h id then first.run id self args h else fallback.run id self args h⟩

theorem dispatch_first (a b : Actions) {h id self args}
    (hit : a.known h id = true) :
    (IteratorBox.Driver.core (extend a b)).call id self args h = (IteratorBox.Driver.core a).call id self args h := by
  simp only [IteratorBox.Driver.core,extend,hit,Bool.true_or,ite_true]

theorem dispatch_rest (a b : Actions) {h id self args}
    (miss : a.known h id = false) :
    (IteratorBox.Driver.core (extend a b)).call id self args h = (IteratorBox.Driver.core b).call id self args h := by
  simp only [IteratorBox.Driver.core,extend,miss,Bool.false_or,Bool.false_eq_true,ite_false]

namespace ValuesPath
open IteratorStream (arrayNext listProto)
open IteratorTrace (arrayProto valuesFn)

def beginAt (h : Memory) (a : ObjectId) : Option Response := do
  let o ← h.node a
  guard (decide (o.prototype = some arrayProto))
  let (i,t) := h.allocate {prototype := some listProto}
  let u ← remember t i (.object a)
  return (.normal (.object i),sequence u i [.number (.ofNat 0)])

def atNat (s : Number) : Option Nat := do
  let .natural i := ArraySearch.truncate s | none
  guard (decide (i ≤ Arrays.maxLength) && s.strictEqual (.ofNat i))
  return i

def step (h : Memory) (i a : ObjectId) (n : Nat) : Option Response := do
  let .primitive (.number len) ← staticRead h a Assign.lengthKey | none
  let k ← atNat len
  if n < k then
    let v ← staticRead h a (Assign.indexKey n)
    return result (sequence h i [.number (.ofNat (n+1))]) v false
  return result (sequence h i []) .undef true

theorem advanced {h i a n out} (ok : step h i a n = some out) (call : Calls Cell) :
    ∃ len k, Get call h a Assign.lengthKey (.object a) h.nodes.length
      (.normal (.primitive (.number len)),h) ∧ atNat len = some k ∧
      ((n < k ∧ ∃ v, Get call h a (Assign.indexKey n) (.object a) h.nodes.length
        (.normal v,h) ∧ out = result (sequence h i [.number (.ofNat (n+1))]) v false) ∨
       (k ≤ n ∧ out = result (sequence h i []) .undef true)) := by
  obtain ⟨v,read,rest⟩ := unpack ok
  cases v with
  | primitive d =>
    cases d with
    | number len =>
      obtain ⟨k,seen,done⟩ := unpack rest
      refine ⟨len,k,IteratorPlan.static_get read call,seen,?_⟩
      by_cases lt : n < k
      · rw [ite_eq_left lt] at done
        obtain ⟨v,hit,eq⟩ := unpack done
        exact .inl ⟨lt,v,IteratorPlan.static_get hit call,(Option.some.inj eq).symm⟩
      · rw [ite_eq_right lt] at done
        exact .inr ⟨Nat.le_of_not_gt lt,(Option.some.inj done).symm⟩
    | _ => cases rest
  | _ => cases rest

def next (h : Memory) (i : ObjectId) : Option Response := do
  let o ← h.node i
  guard (decide (o.prototype = some listProto))
  let .object a ← localValue h (privateKey i) | none
  match (data h).sequences.lookup i with
  | some [] => return result h .undef true
  | some [.number n] => step h i a (← atNat n)
  | _ => none

theorem exhausted {h : Memory} {i o a} (node : h.node i = some o)
    (valid : o.prototype = some listProto)
    (owner : localValue h (privateKey i) = some (.object a))
    (closed : (data h).sequences.lookup i = some []) : next h i = some (result h .undef true) := by
  rw [next,node]
  change (do guard (decide (o.prototype = some listProto))
             let .object a ← localValue h (privateKey i) | none
             match (data h).sequences.lookup i with
             | some [] => return result h .undef true
             | some [.number n] => step h i a (← atNat n)
             | _ => none) = _
  rw [decide_eq_true valid,owner,closed]
  rfl

def actions : Actions :=
  ⟨fun _ fn => fn == valuesFn || fn == arrayNext,
   fun fn self args h => do
     let .object i := self | none
     guard args.isEmpty
     if fn = valuesFn then beginAt h i else next h i⟩

end ValuesPath
end JsProof.Test262.IteratorInner

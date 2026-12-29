import Test262TypedSortGateRead
import Test262TypedArrayLinks

/-!
Retrieve sort and toSorted through the typed prototype chain.
Only the callability of each comparator is observable. Thus ordinary
object, array and RegExp values can be projected to plain heap nodes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Capacity)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout target callbackId firstId secondId)
open TypedArrayIndex (Sample Prepared)
open KeyedTable.Read (Reader take datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family raises create binding same finish nat)

open TypedArrayFamily (projection address)
open TypedArrayBrands (Entry resolve enter)

def Candidate.value : Candidate → V
  | .scalar d => .primitive d
  | .symbol => .symbol 8
  | .array => .object secondId
  | .regexp | .object => .object firstId
  | .function => .object callbackId

def Candidate.reject : Candidate → Bool
  | .scalar .undef | .function => false
  | _ => true

theorem invalid_iff (l : Layout) (c : Capacity) (x : Candidate) :
    x.reject = true ↔ TypedArrayBrands.comparatorOK (l.store c) [x.value] = false := by
  cases x
  case scalar d => cases d <;> constructor <;> intro h <;> first | rfl | cases h
  all_goals constructor <;> intro h <;> first | rfl | cases h

def entry (copy : Bool) : Entry :=
  if copy then ⟨30,.prototype,"toSorted",1,.comparator⟩ else ⟨26,.prototype,"sort",1,.comparator⟩

def name (copy : Bool) := if copy then "toSorted" else "sort"

theorem found (copy : Bool) : resolve .prototype (name copy) = some (entry copy) := by
  cases copy <;> rfl

def Inherited (l : Layout) (c : Capacity) (copy : Bool) (x : Candidate) :=
  let h := projection l.kind .prototype (.named (name copy))
  let k := TypedArrayProperties.propertyKey (.named (name copy))
  let s := l.store c
  (∀ callbacks : Calls Unit, Get callbacks h (address .prototype l.kind) k target 2
      (.normal (.object (entry copy).id),h)) ∧
  TypedArrayBrands.call s (.object (entry copy).id) target [x.value] =
    enter s target [x.value] .comparator

theorem lookup (l : Layout) (c : Capacity) (copy : Bool) (x : Candidate) : Inherited l c copy x := by
  have hit := TypedArrayStates.inherited_method (found copy) l c [x.value]
  cases copy <;> exact hit

theorem rejects (l : Layout) (c : Capacity) (copy : Bool) {x : Candidate}
    (bad : x.reject = true) :
    Inherited l c copy x ∧
    TypedArrayBrands.call (l.store c) (.object (entry copy).id) target [x.value] =
      some (.fail .comparator) := by
  have get := lookup l c copy x
  exact ⟨get,get.2.trans (TypedArrayBrands.comparison_first ((invalid_iff l c x).mp bad))⟩

theorem cannot_mask (l : Layout) (c : Capacity) {x : Candidate}
    (bad : x.reject = true) (receiver : V) :
    enter (l.store c) receiver [x.value] .comparator = some (.fail .comparator) :=
  TypedArrayBrands.comparison_first ((invalid_iff l c x).mp bad)

theorem callable (l : Layout) (cap : Capacity) :
    TypedArrayBrands.comparatorOK (l.store cap) [Candidate.function.value] = true := rfl
end JsProof.Test262.TypedSortGate

import Test262IteratorLocateResolve
import Test262IteratorResizeCallbackCalls

/-!
Project the MayNeedBigInt helper on the fixed intrinsic graph. The
two global constructor bindings are objects. Each is distinct from
the string "undefined". The branches therefore test the receiver's
ordinary prototype chain. Resizing preserves this chain.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorLocate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial emitted)
open IteratorStable (Setup Rule Write Mutation Action Engine)
open ArraySearch (Method)
open KeyedTable.Read (take text word datum Reader)
open IteratorResize.Read (nat name)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (shape base cells concrete selected)

def helper (e : Element) (derived : Bool) (n : Nat) : Option V := do
  let h := shape e derived
  let .object i ← h.read "BigInt64Array" | none
  if ← h.instanceTest (.object 7) i then return emitted true n
  let .object j ← h.read "BigUint64Array" | none
  return emitted (← h.instanceTest (.object 7) j) n

set_option maxHeartbeats 800000 in
theorem helper_kind (e : Element) (derived : Bool) (n : Nat) :
    helper e derived n = some (emitted (format e).big n) := by
  cases e <;> cases derived <;> rfl

set_option exponentiation.threshold 4096 in
theorem exact_argument {n : Nat} (small : n ≤ 10) :
    (Number.ofNat n).finiteUnits = some (false,n * 2^1074) :=
  Number.natural_exact (Nat.le_trans small (by decide))

def plan (r : Region) (s : Buffer) : Plan := ⟨s,r,none⟩
def ops (r : Region) (s : Buffer) (big : Bool) := base (plan r s) big

def slot (m : Method) (o : Option V) :=
  if m = .includes then some (o.getD .undef) else o

structure Access (r : Region) (s : Buffer) (e : Element) (le : Bool) (b : Block) : Prop where
  length : ∀ h, (ops r s (format e).big).get h owner lengthKey =
    some (.normal (ArrayFrom.index ((r.record e b).length.getD 0)),h)
  get : ∀ h k, k < Arrays.maxLength → (ops r s (format e).big).get h owner (indexKey k) =
    some (.normal ((concrete r e le b k).getD .undef),h)
  presence : ∀ h k, k < Arrays.maxLength → (ops r s (format e).big).has h owner (indexKey k) =
    some (.normal (concrete r e le b k).isSome,h)
  search : ∀ h m k, k < Arrays.maxLength →
    ArraySearch.probe (ops r s (format e).big) m h owner k =
      some (.normal (slot m (concrete r e le b k)),h)

variable {r : Region} {s : Buffer} {e : Element} {le : Bool} {b : Block}

theorem state (r : Region) (s : Buffer) (h : Memory) : (plan r s).atState h.extra = s := by
  rw [Plan.atState]
  cases h.extra.resized <;> rfl

theorem bound (r : Region) (s : Buffer) : cells r s ≤ s.size := by
  unfold cells
  cases hit : r.length s.size with
  | none => exact Nat.zero_le _
  | some _ => exact Nat.le_trans (Nat.le_add_left ..) (IteratorResize.room hit)

theorem combine (m : Method) {p : ArraySearch.Ops State} {h : Memory} {k : Nat}
    {o : Option V}
    (value : p.get h owner (indexKey k) = some (.normal (o.getD .undef),h))
    (existsKey : p.has h owner (indexKey k) = some (.normal o.isSome,h)) :
    ArraySearch.probe p m h owner k = some (.normal (slot m o),h) := by
  by_cases includes : m = .includes
  · subst m
    rw [ArraySearch.includes_get,ArraySearch.read,value];rfl
  rw [slot,ite_eq_right includes]
  cases o with
  | none => exact ArraySearch.missing includes existsKey
  | some v =>
    rw [ArraySearch.present includes existsKey,ArraySearch.read,value];rfl

theorem access (r : Region) (image : Image e le s b) : Access r s e le b := by
  have same (h : Memory) : Image e le ((plan r s).atState h.extra) b := by
    rw [state];exact image
  refine ⟨fun h => IteratorResizeCallback.numeric (p:=plan r s) (same h),?_,?_,?_⟩
  · intro h k small
    rw [ops,IteratorResizeCallback.get_key small,Plan.read,state,
      IteratorResizeCallback.projected image]
    rfl
  · intro h k small
    rw [ops,IteratorResizeCallback.has_key small,Plan.read,state,
      IteratorResizeCallback.projected image]
    rfl
  · intro h m k small
    rw [IteratorResizeCallback.projected image]
    refine combine m ?_ ?_
    · rw [ops,IteratorResizeCallback.get_key small,Plan.read,state];rfl
    · rw [ops,IteratorResizeCallback.has_key small,Plan.read,state];rfl
end JsProof.Test262.IteratorLocate

import Test262TypedChangeInvalidBrand
import ObjectKeys

/-!
Object.entries and Object.keys both visit every enumerable own string
key of the ordinary record. The receiver is read once from a fresh
data property. Enumeration uses the canonical array-index order.
Duplicate data-property definitions overwrite in place before traversal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeInvalid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Capacity)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout target firstId secondId)
open TypedArraySetup (Request)
open KeyedTable.Read (Reader take text datum)
open Assignments (ascii)
open TypedCallback.Read (family binding nat)
open TypedArrayBrands (Entry resolve enter)
open TypedArrayFamily (address projection)
open TypedArrayStates (bufferId)
open TypedArrays (read)

def borrow (m : Method) (v : V) :=
  TypedArrayBrands.dispatch realm (.object m.entry.id) (.object TypedArrayBrands.prototypeId)
    (v :: m.args) .call

theorem borrowed_call (m : Method) (v : V) : borrow m v = call m v := by
  cases m <;> rfl

def label (x : Text) := Key.string x

def record : Object → Table → Object
  | o,[] => o
  | o,(s,x)::xs => record (o.put (label s) (.fresh x.value)) xs

def safe (o : Object) : Prop :=
  o.Unique ∧ ∀ k, (o.own k).isSome = true → ∃ s v,
    k = label s ∧ o.own k = some (.fresh v) ∧ read realm.slots v = none

def checked (xs : Table) := xs.all fun x => x.2.invalid

theorem filled {xs : Table} {o : Object} (start : safe o) (ok : checked xs = true) :
    safe (record o xs) := by
  induction xs generalizing o with
  | nil => exact start
  | cons pair xs ih =>
    obtain ⟨s,x⟩ := pair
    rw [checked,List.all_cons,Bool.and_eq_true] at ok
    apply ih _ ok.2
    refine ⟨start.1.put _ _,?_⟩
    intro k has
    by_cases eq : k = label s
    · subst k
      exact ⟨s,x.value,rfl,Object.own_put ..,unbranded x ok.1⟩
    · rw [Object.own_put_other _ eq] at has
      obtain ⟨s',v,rfl,hit,absent⟩ := start.2 _ has
      exact ⟨_,v,rfl,(Object.own_put_other _ eq _).trans hit,absent⟩

def Each (m : Method) (o : Object) (k : Key) : Prop :=
  ∃ s v, k = label s ∧ o.own k = some (.fresh v) ∧
    (∀ cb : Calls Unit, Get cb (⟨[o],()⟩ : Heap Unit) 0 k (.object 0) 1
      (.normal v,⟨[o],()⟩)) ∧
    read realm.slots v = none ∧ borrow m v = some (.fail .slot)

structure Loop (m : Method) (o : Object) : Prop where
  sorted : o.ownKeys.Pairwise (fun a b => a.rank ≤ b.rank)
  unique : o.ownKeys.Nodup
  covers : ∀ k, k ∈ o.ownKeys ↔ (o.own k).isSome = true
  visits : ∀ k ∈ o.ownKeys, Each m o k

theorem enumerated {xs : Table} (m : Method) (ok : checked xs = true) :
    Loop m (record {} xs) := by
  have initial : safe {} := ⟨.nil,by intro k has; cases has⟩
  have data := filled initial ok
  refine ⟨Object.ownKeys_sorted _,Object.ownKeys_unique data.1,Object.mem_ownKeys _,?_⟩
  intro k mem
  obtain ⟨s,v,rfl,hit,absent⟩ := data.2 k ((Object.mem_ownKeys _ _).mp mem)
  exact ⟨s,v,rfl,hit,fun _ => ⟨_,.own rfl hit,.data⟩,absent,
    (borrowed_call m v).trans (rejects m absent)⟩
end JsProof.Test262.TypedChangeInvalid

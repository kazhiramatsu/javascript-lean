import ObjectIteratorZipShape
import ObjectArrayCreate

/-!
Joint iteration §§1–2, finishResults. Array rows are dense. Keyed
rows start without a prototype and receive fresh writable, enumerable,
configurable properties in acquisition order. Refuse duplicate keys,
length mismatch, and any array outside the supported size domain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

inductive Format where
  | array (prototype : ObjectId)
  | keyed (keys : List Key)

def fields : List Key → List Value → Object → Option Object
  | [],[],o => some o
  | k::ks,v::vs,o =>
    if (o.own k).isSome then none else fields ks vs (o.put k (.fresh v))
  | _,_,_ => none

def make (fmt : Format) (vs : List Value) : Option Object :=
  match fmt with
  | .array p => Arrays.literal (some p) (vs.map some)
  | .keyed ks => fields ks vs {}

def atColumn {A : Type} : List A → Nat → Option A
  | [],_ => none
  | x::_,0 => some x
  | _::tail,k+1 => atColumn tail k

variable {xs : List Key} {vs : List Value} {o out : Object}

theorem fields_order (ok : fields xs vs o = some out) :
    out.prototype = o.prototype ∧ out.creationOrder = o.creationOrder ++ xs ∧
    (∀ k d, o.own k = some d → out.own k = some d) ∧
    (∀ (i : Nat) k v, atColumn xs i = some k → atColumn vs i = some v → out.own k = some (.fresh v)) := by
  induction xs generalizing vs o with
  | nil =>
    cases vs with
    | nil =>
      cases ok
      exact ⟨rfl,(List.append_nil _).symm,fun _ _ e => e,fun i _ _ e => by cases i <;> cases e⟩
    | cons => cases ok
  | cons k ks ih =>
    cases vs with
    | nil => cases ok
    | cons v tail =>
      rw [fields] at ok
      cases hit : o.own k <;> rw [hit] at ok
      · obtain ⟨proto,order,preserve,data⟩ := ih ok
        refine ⟨proto,?_,?_,?_⟩
        · rw [order,Object.creationOrder_put,hit]
          exact List.append_assoc _ [k] _
        · intro q d h
          have distinct : q ≠ k := by intro eq; subst q; cases hit.symm.trans h
          apply preserve
          rw [Object.own_put_other _ distinct]
          exact h
        · intro i q a key value
          cases i with
          | zero =>
            cases key
            cases value
            exact preserve _ _ (Object.own_put _ _ _)
          | succ j => exact data j q a key value
      · cases ok

theorem keyed_order (ok : make (.keyed xs) vs = some out) :
    out.prototype = none ∧ out.creationOrder = xs ∧
    ∀ (i : Nat) k v, atColumn xs i = some k → atColumn vs i = some v → out.own k = some (.fresh v) := by
  obtain ⟨proto,order,_,data⟩ := fields_order (xs := xs) (vs := vs) (o := {}) ok
  exact ⟨proto,order,data⟩

theorem array_width {p} (ok : make (.array p) vs = some out) :
    Arrays.lengthOf out = some (vs.length,true) ∧ out.prototype = some p := by
  have setup := Arrays.literal_length (proto := some p) (xs := vs.map some) ok
  rw [List.length_map] at setup
  exact setup

theorem fresh {fmt : Format} (h : Heap S) (ok : make fmt vs = some out) :
    ∃ o, make fmt vs = some o ∧ h.node (h.allocate o).1 = none ∧
      (h.allocate o).2.node (h.allocate o).1 = some o :=
  ⟨_,ok,h.allocate_fresh _,h.node_allocate _⟩

end JsProof.Objects.Iteration.Zip

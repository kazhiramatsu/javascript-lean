import Test262TemporalPartial
import Test262TemporalPrecisionBag
import Test262TemporalHelpers
import ObjectTemporalConstrainCivil

/-!
Ordinary update records. An explicit undefined creates an own data
property. An absent key instead follows the clean prototype. Both
produce undefined, even though their lookup paths differ.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldCopy
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready New)
open TemporalTypes (Part Clean)
open TemporalHelpers (Helper)
open Rounding (Civil)

abbrev Bag := List (Part × Literal)

def entry (k : Part) : Bag → Option Literal
  | [] => none
  | (name,a)::rest => if k = name then some a else entry k rest

def read (xs : Bag) (k : Part) := (entry k xs).getD .missing

def build (r : Realm) : Bag → Object
  | [] => {prototype := some r.objectProto}
  | (name,a)::rest => (build r rest).put name.key (.fresh a.value)

theorem owns (r : Realm) (xs : Bag) (k : Part) :
    (build r xs).own k.key = (entry k xs).map (fun v => Descriptor.fresh v.value) := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨name,a⟩ := pair
    rw [entry,build]
    by_cases h : k = name
    · rw [ite_eq_left h,h,Object.own_put]; rfl
    · rw [ite_eq_right h,Object.own_put_other _ (TemporalTypes.apart h)]
      exact ih

theorem parent (r : Realm) (xs : Bag) : (build r xs).prototype = some r.objectProto := by
  induction xs with
  | nil => rfl
  | cons pair xs ih => obtain ⟨_,_⟩ := pair; exact ih

variable {S : Type} {r : Realm} {w t u v z : World S} {i j b : ObjectId}
  {xs : Bag} {k : Part} {f : Family} {x y : Payload} {strict : Bool}

def Stored (r : Realm) (xs : Bag) (i : ObjectId) (w : World S) :=
  w.heap.node i = some (build r xs) ∧ w.internal i = none

def Seen (w : World S) (i : ObjectId) (xs : Bag) (k : Part) :=
  ∀ calls, Get calls w.heap i k.key (.object i) 2 (.normal (read xs k).value,w.heap)

theorem Stored.visible (h : Stored r xs i w) (clean : Clean r w) (k : Part) :
    Seen w i xs k := by
  intro calls
  have property := owns r xs k
  unfold read
  cases hit : entry k xs with
  | none =>
    rw [hit] at property
    obtain ⟨o,node,stop,absent⟩ := clean
    exact ⟨_,Search.parent h.1 property (parent _ _) (.missing node (absent _) stop),Objects.Read.absent⟩
  | some a =>
    rw [hit] at property
    exact ⟨_,Search.own h.1 property,Objects.Read.data⟩

def present (xs : Bag) (k : Part) := decide (read xs k ≠ .missing)

def keys : Family → List Part
  | .duration => TemporalTypes.durationKeys
  | f => TemporalTypes.fields true f

def order (f : Family) :=
  if f = .duration then keys f else [.calendar,.timeZone] ++ keys f

inductive Collected (w : World S) (i : ObjectId) (xs : Bag) : List Part → Prop where
  | nil : Collected w i xs []
  | cons {k ks} : Seen w i xs k → Collected w i xs ks → Collected w i xs (k::ks)

theorem collect (h : Stored r xs i w) (clean : Clean r w) (ks : List Part) :
    Collected w i xs ks := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih => exact .cons (h.visible clean k) ih

theorem explicit (r : Realm) (hit : entry k xs = some .missing) :
    (build r xs).own k.key = some (.fresh .undef) ∧ read xs k = .missing := by
  rw [owns,read,hit]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.TemporalFieldCopy

import Test262TemporalISOResolution

/-!
Store a dynamic value at one selected field in a literal while preserving the other data descriptors and property order. Prove prior reads independent of the substitution and the final Get of the new value.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldValue
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii str)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan prepared)
open TemporalISOResolution (Context site keys supported leading)
open Conversion (toStringKey)
open Values (Datum)
open Assign (lengthKey indexKey)
variable {S : Type} {w t u v z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {a i j fn n : Nat} {strict : Bool} {xs : Bag} {x y : V}

variable {target : Part} {val : V}

def build (r : Realm) (target : Part) (val : V) : Bag → Object
  | [] => {prototype := some r.objectProto}
  | (k,a)::rest =>
    (build r target val rest).put k.key (if k = target then .fresh val else a.data)

def objAt (target : Part) (val : V) (k : Part) (x : Atom) :=
  if k = target then Descriptor.fresh val else x.data

theorem owns (r : Realm) (target : Part) (val : V) (xs : Bag) (k : Part) :
    (build r target val xs).own k.key = (TemporalTypes.lookup k xs).map (objAt target val k) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a,x⟩ := p
    rw [TemporalTypes.lookup,build]
    by_cases h : k = a
    · rw [ite_eq_left h,h,Object.own_put]; rfl
    · rw [ite_eq_right h,Object.own_put_other _ (TemporalTypes.apart h)]
      exact ih

theorem parent (r : Realm) (target : Part) (val : V) (xs : Bag) :
    (build r target val xs).prototype = some r.objectProto := by
  induction xs with
  | nil => rfl
  | cons p rest ih => obtain ⟨_,_⟩ := p; exact ih

def Held (r : Realm) (target : Part) (val : V) (i : Nat) (xs : Bag) (w : World S) :=
  w.heap.node i = some (build r target val xs) ∧ w.internal i = none

theorem Held.read {k : Part} (hit : Held r target val i xs w) (c : Clean r w) (h : k ≠ target) :
    TemporalTypes.Seen w i k (TemporalTypes.lookup k xs) := by
  intro calls
  have prop := owns r target val xs k
  cases eq : TemporalTypes.lookup k xs with
  | none =>
    rw [eq] at prop
    obtain ⟨o,node,stop,none⟩ := c
    exact ⟨_,Search.parent hit.1 prop (parent _ _ _ _) (.missing node (none k) stop),
      Objects.Read.absent⟩
  | some v =>
    rw [eq,Option.map_some,objAt,ite_eq_right h] at prop
    exact ⟨_,Search.own hit.1 prop,Objects.Read.data⟩

theorem Held.access {ks : List Part} (hit : Held r target val i xs w) (c : Clean r w)
    (h : target ∉ ks) (ok : scan xs ks = true) : Access w i xs ks := by
  unfold scan at ok
  induction ks with
  | nil => exact .nil
  | cons k rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .more (hit.read c (fun eq => h (List.mem_cons.mpr (.inl eq.symm))))
      (prepared ok.1) (ih (fun mem => h (List.mem_cons_of_mem _ mem)) ok.2)

def ReadAt (w : World S) (i : Nat) (target : Part) (val : V) :=
  ∀ calls, Get calls w.heap i target.key (.object i) 2 (.normal val,w.heap)

theorem Held.last (hit : Held r target val i xs w) (ok : TemporalISOResolution.present xs target = true) :
    ReadAt w i target val := by
  intro calls
  have prop := owns r target val xs target
  unfold TemporalISOResolution.present at ok
  cases h : TemporalTypes.lookup target xs with
  | none => rw [h] at ok; cases ok
  | some x =>
    rw [h,Option.map_some,objAt,ite_eq_left (rfl : target = target)] at prop
    exact ⟨_,Search.own hit.1 prop,Objects.Read.data⟩

end JsProof.Test262.TemporalFieldValue

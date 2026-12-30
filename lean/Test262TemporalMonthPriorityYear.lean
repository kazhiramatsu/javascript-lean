import Test262TemporalISOResolution
import Test262TemporalFactoryOptionArray
import ObjectStringConversion
import ObjectStringSegment

/-!
A year supplied as Symbol() is allocated even when preparation stops while reading the month code. Preserve the original property creation order and distinguish presence from actual access to the symbol.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthPriority
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom Stored)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan reads)
open FieldOrder (parseCode Code)
open TemporalISOResolution (Context site keys shape supported Trial initial witness)
open TemporalFieldOrder (Prepared prepares prepared)
open IntrinsicOwn (Reads)
open Assign (lengthKey indexKey)
variable {S : Type} {w t u v z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {a i j fn n : Nat} {strict : Bool} {xs : Bag} {s : Text} {fault : Fault}

def beforeYear (f : Family) := (keys f).takeWhile (fun k => decide (k ≠ .year))

theorem year_is_last (h : supported f = true) :
    keys f = beforeYear f ++ [.year] := by
  cases f <;> first | rfl | cases h

theorem year_not_before (h : supported f = true) : .year ∉ beforeYear f := by
  cases f <;> first | decide | cases h

theorem earlier (h : supported f = true) :
    .year ∉ TemporalISOResolution.leading f := by
  cases f <;> first | decide | cases h

/-- The numeric placeholder in the bag reserves a position only.
    The stored descriptor at that position holds a fresh Symbol. -/
def build (r : Realm) (n : SymbolId) : Bag → Object
  | [] => {prototype := some r.objectProto}
  | (k,a)::rest =>
    (build r n rest).put k.key (if k = .year then .fresh (.symbol n) else a.data)

def objAt (n : SymbolId) (k : Part) (x : Atom) :=
  if k = .year then Descriptor.fresh (.symbol n) else x.data

theorem owns (r : Realm) (n : SymbolId) (xs : Bag) (k : Part) :
    (build r n xs).own k.key = (TemporalTypes.lookup k xs).map (objAt n k) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a,x⟩ := p
    rw [TemporalTypes.lookup,build]
    by_cases h : k = a
    · rw [ite_eq_left h,h,Object.own_put]; rfl
    · rw [ite_eq_right h,Object.own_put_other _ (TemporalTypes.apart h)]
      exact ih

theorem parent (r : Realm) (n : SymbolId) (xs : Bag) :
    (build r n xs).prototype = some r.objectProto := by
  induction xs with
  | nil => rfl
  | cons p rest ih => obtain ⟨_,_⟩ := p; exact ih

def Held (r : Realm) (n i : Nat) (xs : Bag) (w : World S) :=
  w.heap.node i = some (build r n xs) ∧ w.internal i = none

theorem Held.read {k : Part} (hit : Held r n i xs w) (c : Clean r w) (h : k ≠ .year) :
    TemporalTypes.Seen w i k (TemporalTypes.lookup k xs) := by
  intro calls
  have prop := owns r n xs k
  cases eq : TemporalTypes.lookup k xs with
  | none =>
    rw [eq] at prop
    obtain ⟨o,node,stop,none⟩ := c
    exact ⟨_,Search.parent hit.1 prop (parent _ _ _) (.missing node (none k) stop),
      Objects.Read.absent⟩
  | some v =>
    rw [eq,Option.map_some,objAt,ite_eq_right h] at prop
    exact ⟨_,Search.own hit.1 prop,Objects.Read.data⟩

theorem Held.access {ks : List Part} (hit : Held r n i xs w) (c : Clean r w)
    (h : .year ∉ ks) (ok : scan xs ks = true) : Access w i xs ks := by
  unfold scan at ok
  induction ks with
  | nil => exact .nil
  | cons k rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .more (hit.read c (fun eq => h (List.mem_cons.mpr (.inl eq.symm))))
      (prepared ok.1) (ih (fun mem => h (List.mem_cons_of_mem _ mem)) ok.2)

def YearRead (w : World S) (i n : Nat) :=
  ∀ calls, Get calls w.heap i Part.year.key (.object i) 2 (.normal (.symbol n),w.heap)

theorem Held.last (hit : Held r n i xs w) (ok : TemporalISOResolution.present xs .year = true) :
    YearRead w i n := by
  intro calls
  have prop := owns r n xs .year
  unfold TemporalISOResolution.present at ok
  cases h : TemporalTypes.lookup .year xs with
  | none => rw [h] at ok; cases ok
  | some x =>
    rw [h] at prop
    exact ⟨_,Search.own hit.1 prop,Objects.Read.data⟩

end JsProof.Test262.TemporalMonthPriority

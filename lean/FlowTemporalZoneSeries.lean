import FlowTemporalZoneModels

/-!
One sequence law handles both plain callbacks and indexed array
callbacks. The shared boundary after splitting includes the label map.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneComposition
open Objects Objects.Temporal
open Values (Text Number)
open TemporalZone (Expected Form Action Zones)
open Objects.Temporal.ZoneString (Zone Verdict label)
open GeneratorMeta (V key ascii num)
open TemporalInvalid (text)
open Flow (Runs)
variable {S A B : Type} {w t u h : World S} {i j k n m : Nat}
  {zs zt zu : Zones} {r : TemporalInvalid.Realm} {strict : Bool} {global : Object}
  {x y : Text} {xs ys : List Text} {z : Zone}
open TemporalInfinity (Series Sequence ForEach Step element)
variable {body : A → Plan S} {act : Step S A} {as bs : List A}


abbrev Access (S A : Type) := World S → Nat → A → Prop
abbrev Read (S A : Type) := Nat → A → TemporalWorld.Code S Unit

def series (read : Read S A) (body : A → Plan S) : Nat → List A → Plan S
  | _,[] => .done ()
  | k,x::xs => seq (lift (read k x)) (seq (body x) (series read body (k+1) xs))

variable {read : Read S A} {access : Access S A}

def Reads (read : Read S A) (access : Access S A) :=
  ∀ {w t k x}, Runs TemporalWorld.system (read k x) w () t ↔ access w k x ∧ w = t

theorem series_iff (get : Reads read access) (ok : ∀ x, Models (body x) (act x)) :
    Models (series read body k as) (fun w t => Series act access w k as t) := by
  induction as generalizing k with
  | nil =>
    constructor
    · intro w zs t zt run
      obtain ⟨rfl,rfl⟩ := done_iff.mp run
      exact ⟨.done,unchanged _ _⟩
    · intro w zs t h
      cases h
      exact ⟨zs,done_iff.mpr ⟨rfl,rfl⟩⟩
  | cons x xs ih =>
    constructor
    · intro w zs t zt run
      rw [series,lifted_step (ok:=fun w => access w k x) get,seq_iff] at run
      obtain ⟨got,_,_,first,last⟩ := run
      obtain ⟨one,u⟩ := (ok x).sound first
      obtain ⟨tail,v⟩ := (ih (k:=k+1)).sound last
      exact ⟨.next got one tail,chain u v⟩
    · intro w zs t h
      cases h with
      | next got one tail =>
        obtain ⟨zu,start⟩ := (ok x).complete (zs:=zs) one
        obtain ⟨zt,finish⟩ := (ih (k:=k+1)).complete (zs:=zu) tail
        refine ⟨zt,?_⟩
        rw [series,lifted_step (ok:=fun w => access w k x) get,seq_iff]
        exact ⟨got,_,_,start,finish⟩

theorem series_append : Trace (series read body k (as ++ bs)) w zs () t zt ↔
    ∃ u zu, Trace (series read body k as) w zs () u zu ∧
      Trace (series read body (k+as.length) bs) u zu () t zt := by
  induction as generalizing k w zs with
  | nil =>
    rw [List.nil_append,List.length_nil,Nat.add_zero]
    constructor
    · exact fun h => ⟨_,_,done_iff.mpr ⟨rfl,rfl⟩,h⟩
    · rintro ⟨_,_,start,h⟩
      obtain ⟨rfl,rfl⟩ := done_iff.mp start
      exact h
  | cons x xs ih =>
    rw [List.cons_append,series,seq_iff,series,List.length_cons,← Nat.add_assoc,Nat.add_right_comm k]
    constructor
    · rintro ⟨_,_,get,steps⟩
      obtain ⟨_,_,one,tail⟩ := seq_iff.mp steps
      obtain ⟨_,_,next,last⟩ := ih.mp tail
      exact ⟨_,_,seq_iff.mpr ⟨_,_,get,seq_iff.mpr ⟨_,_,one,next⟩⟩,last⟩
    · rintro ⟨_,_,left,last⟩
      obtain ⟨_,_,get,steps⟩ := seq_iff.mp left
      obtain ⟨_,_,one,next⟩ := seq_iff.mp steps
      exact ⟨_,_,get,seq_iff.mpr ⟨_,_,one,ih.mpr ⟨_,_,next,last⟩⟩⟩

end JsProof.Test262.TemporalZoneComposition

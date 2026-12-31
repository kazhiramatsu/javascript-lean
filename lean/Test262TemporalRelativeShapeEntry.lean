import Test262TemporalRelativeReject

/-!
Resolve the constructor once per duration. Both initialized operands survive until the last assertion. The same realm supplies two distinct error constructors.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeShape
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Atom Bag Fault TypeErrorInfo Global)
open TemporalRelativeReject (Action Method Home Operands Constructed Second)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V}

structure Installed (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (a : Action)
    (w : World S) : Prop where
  home : Home r fn a w
  errors : Global r e a.method.site w

theorem Installed.keep (h : Installed r e fn a w) (ext : w.extendsHeap t) :
    Installed r e fn a t := ⟨h.home.keep ext,h.errors.preserved ext⟩

open TemporalDurationReject.Example (realm world global) in
theorem exampleHeap (a : Action) : Installed realm ⟨8,9⟩ 11 a (world a.method.site) :=
  ⟨TemporalRelativeReject.exampleHeap a,global _⟩

def pairOK (m : Method) (y : Option Input) : Bool :=
  match m,y with
  | .compare,some b => TemporalRelativeReject.prepared b
  | .round,none | .total,none => true
  | _,_ => false

structure Bound (strict : Bool) (r : Realm) (first : Input) (second : Option Input)
    (i j : ObjectId) (w t : World S) : Prop where
  initial : ∃ u, Constructed strict r w first i u ∧ Second strict r u i second j t
  present : Operands r t i j
  preserve : w.extendsHeap t

theorem bindPair {first second} (strict : Bool) (h : Installed r e fn a w)
    (one : TemporalRelativeReject.prepared first = true) (two : pairOK a.method second = true) :
    ∃ i j t, Bound strict r first second i j w t := by
  obtain ⟨i,t,init,obj,wt⟩ := TemporalRelativeReject.create strict h.home one
  cases second with
  | none => exact ⟨i,i,t,⟨_,init,rfl,rfl⟩,⟨obj,obj⟩,wt⟩
  | some b =>
    have ok : TemporalRelativeReject.prepared b = true := by
      cases he : a.method <;> rw [he] at two <;> first | exact two | cases two
    obtain ⟨j,v,fresh,peer,tv⟩ := TemporalRelativeReject.create strict (h.home.keep wt) ok
    have diff : j ≠ i := by
      intro eq
      obtain ⟨_,_,_,created,_⟩ := fresh.2.2
      obtain ⟨_,_,_,_,node⟩ := obj.ready
      rw [← eq,created.2.2.1] at node
      cases node
    exact ⟨i,j,v,⟨t,init,fresh,diff⟩,⟨obj.more tv,peer⟩,World.append wt tv⟩

end JsProof.Test262.TemporalRelativeShape

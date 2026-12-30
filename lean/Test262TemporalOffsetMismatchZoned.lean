import Test262TemporalOffsetMismatchEnter

/-!
Successive calls preserve the original bag and any preexisting
receiver. Exception objects are fresh in the common realm.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetMismatch
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Operands)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Part)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Civil)
open TemporalOffsetTypes (Home Entry)
open Objects.Temporal.OffsetMismatch (Fields Rejected denied)
variable {S : Type} {w t u z : World S} {r : Realm} {te : TypeErrorInfo}
  {b : Entry} {p : Program} {strict later : Bool} {v : V} {x y : Text} {opt : Option Text}
  {i j k : ObjectId} {m : Method} {a : Action} {fn : ObjectId} {obj : CivilBag}

open TemporalTypes (Stored)
open TemporalInvalid (Caught)
open TemporalOffsetTypes (Built)

def Resolved (strict : Bool) (r : Realm) (s : Site) (w : World S) :=
  s.target.Listed ∧ TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target ∧
  r.calls r.fn = true

theorem resolve (strict : Bool) (h : Home r te fn b w) :
    Resolved strict r b.site w :=
  ⟨TemporalOffsetTypes.listed _,h.global.site.resolved strict,h.global.site.callable⟩

structure Attempt (strict : Bool) (r : Realm) (a : Action) (fn i k : ObjectId)
    (obj : CivilBag) (later : Bool) (w z : World S) : Prop where
  method : Resolved strict r a.site w
  receiver : a ≠ .create → Peer r i w
  run : ∃ t, Started r a fn i k later w t ∧ Stored r obj.bag k t ∧
    Examined t k obj ∧ Caught r t z

theorem attempt (strict late : Bool) (h : Home r te fn (.zoned a) w)
    (bound : a ≠ .create → Peer r i w) (source : Stored r obj.bag k w) (ok : obj.check = true) :
    ∃ z, Attempt strict r a fn i k obj late w z ∧ w.extendsHeap z := by
  obtain ⟨t,entry,wt⟩ := started h bound k late
  have keep := h.keep wt
  obtain ⟨z,caught,tz⟩ := TemporalInvalid.caught keep.global.site
  have existsHere := source.preserved wt
  exact ⟨_,⟨resolve strict h,bound,t,entry,existsHere,examined keep.clean existsHere ok,
    caught⟩,World.append wt tz⟩

def twice (a : Action) := a = .compare ∨ a = .create

def BagCalls (strict : Bool) (r : Realm) (a : Action) (fn i : ObjectId)
    (obj : CivilBag) (w z : World S) :=
  ∃ k u t, TemporalTypes.Made r w obj.bag k u ∧ Attempt strict r a fn i k obj false u t ∧
    ((twice a ∧ Attempt strict r a fn i k obj true t z) ∨ (¬ twice a ∧ t = z))

theorem bagCalls (strict : Bool) (h : Home r te fn (.zoned a) w)
    (bound : a ≠ .create → Peer r i w) (ok : obj.check = true) :
    ∃ z, BagCalls strict r a fn i obj w z ∧ w.extendsHeap z := by
  obtain ⟨k,u,made,stored,wu⟩ := TemporalTypes.made r w obj.bag
  obtain ⟨t,first,ut⟩ := attempt strict false (h.keep wu)
    (fun ne => (bound ne).more wu) stored ok
  have wt := World.append wu ut
  by_cases two : a = .compare ∨ a = .create
  · obtain ⟨z,second,tz⟩ := attempt strict true (h.keep wt)
      (fun ne => (bound ne).more wt) (stored.preserved ut) ok
    exact ⟨_,⟨_,_,_,made,first,.inl ⟨two,second⟩⟩,World.append wt tz⟩
  · exact ⟨_,⟨_,_,_,made,first,.inr ⟨two,rfl⟩⟩,wt⟩

def StringCalls (strict : Bool) (r : Realm) (fn : ObjectId) (x : Text) (w z : World S) :=
  ∃ f u t, OffsetMismatch.read x = some f ∧
    Resolved strict r TemporalZoneBag.Kind.create.site w ∧ Rejected f ∧ Caught r w u ∧
    Resolved strict r TemporalZoneBag.Kind.create.site u ∧ Explicit r fn u t ∧ Rejected f ∧ Caught r t z

theorem stringCalls (strict : Bool) (h : Home r te fn (.zoned .create) w)
    (ok : invalid x = true) : ∃ z, StringCalls strict r fn x w z ∧ w.extendsHeap z := by
  obtain ⟨f,read,bad⟩ := invalid_rejects ok
  obtain ⟨u,first,wu⟩ := TemporalInvalid.caught h.global.site
  obtain ⟨t,mode,ut⟩ := explicit (h.keep wu)
  have wt := World.append wu ut
  obtain ⟨z,second,tz⟩ := TemporalInvalid.caught (h.keep wt).global.site
  exact ⟨_,⟨f,u,t,read,resolve strict h,bad,first,resolve strict (h.keep wu),mode,bad,second⟩,
    World.append wt tz⟩

end JsProof.Test262.TemporalOffsetMismatch

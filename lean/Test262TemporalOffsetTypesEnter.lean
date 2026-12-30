import Test262TemporalOffsetTypesAccess

/-!
Arguments are evaluated before conversion. The from options literal
exists but is never queried. For round, largestUnit precedes relativeTo.
For total, conversion fails before unit is read.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Caught Fault Part)
open TemporalCalendar (Sample Make)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneTypes (Plain Encoded encoded)
variable {S : Type} {w t u z : World S} {r : Realm} {te : TypeErrorInfo}
  {b : Entry} {p : Program} {strict : Bool} {v : V} {x : Text} {opt : Option Text}
  {i j k : ObjectId} {m : Method} {a : TemporalZoneBag.Kind} {fn : ObjectId}

open TemporalRelativeReject (Entered Earlier)
open TemporalPrecision (Seen)

def wrapper (m : Method) (k : ObjectId) := (action m).options (.object k)

def Relative (r : Realm) (fn : ObjectId) (m : Method) (i j k : ObjectId) (w t : World S) :=
  let id := w.heap.nodes.length
  let args := wrapper m k
  let u := w.push (args.object r fn) none
  Entered r m i j id u t ∧ Earlier t id (action m) (.object k) ∧
    Seen t id args .relativeTo ∧ args.lookup .relativeTo = .object k

theorem relative (h : Home r te fn (.relative m) w) (pair : Bound r (.relative m) i j w)
    (k : ObjectId) : ∃ t, Relative r fn m i j k w t ∧ w.extendsHeap t := by
  obtain ⟨_,node,_,wu⟩ := World.push_state w ((wrapper m k).object r fn) none
  obtain ⟨t,entered,ut⟩ := TemporalRelativeReject.entered m w.heap.nodes.length (pair.more wu).operands
  have wt := World.append wu ut
  have see := TemporalPrecision.visible (h.keep wt).options (ut.2 _ _ node).1
  refine ⟨_,⟨entered,?_,see _,rfl⟩,wt⟩
  intro eq
  change m = .round at eq
  subst m
  exact ⟨see _,rfl,by decide⟩

def Copy (r : Realm) (i : ObjectId) (w t : World S) :=
  Held r w (peer .compare) i ∧ ∃ id, Created r w (peer .compare) id t ∧
    Held r t (peer .compare) id ∧ id ≠ i

theorem copy (pair : Bound r (.zoned .compare) i j w) :
    ∃ t, Copy r i w t ∧ w.extendsHeap t := by
  obtain ⟨id,t,made,new,more⟩ := TemporalRound.create (p := peer .compare) r w (by decide)
  refine ⟨t,⟨pair,id,made,new,?_⟩,more⟩
  intro eq
  obtain ⟨_,_,_,_,node⟩ := (Held.ready pair)
  rw [← eq,made.2.2.1] at node
  cases node

def Allowed (b : Entry) (opt : Option Text) : Prop :=
  match opt with
  | none => b ≠ .zoned .create
  | some x => b = .zoned .create ∧ TemporalInvalid.validOffset x = true

def Enter (r : Realm) (fn : ObjectId) (b : Entry) (i j k : ObjectId)
    (opt : Option Text) (later : Bool) (w t : World S) : Prop :=
  match b with
  | .relative m => Relative r fn m i j k w t
  | .zoned .create => ∃ x, opt = some x ∧ t = w.push (TemporalInvalid.options r x) none
  | .zoned .compare => if later then Copy r i w t else w = t
  | .zoned a => w = t ∧ TemporalInvalid.Enters a.site w i [.object k]

theorem enter {later : Bool} (h : Home r te fn b w) (pair : Bound r b i j w)
    (k : ObjectId) (mode : Allowed b opt) :
    ∃ t, Enter r fn b i j k opt later w t ∧ w.extendsHeap t := by
  cases b with
  | relative m => exact relative h pair k
  | zoned a =>
    cases a with
    | create =>
      cases opt with
      | none => exact (mode rfl).elim
      | some x =>
        obtain ⟨_,_,_,more⟩ := World.push_state w (TemporalInvalid.options r x) none
        exact ⟨_,⟨x,rfl,rfl⟩,more⟩
    | compare =>
      cases later with
      | true => exact copy pair
      | false => exact ⟨_,rfl,World.unchanged _⟩
    | _ => exact ⟨_,⟨rfl,TemporalInvalid.enters (pair.ready rfl) _⟩,World.unchanged _⟩

end JsProof.Test262.TemporalOffsetTypes

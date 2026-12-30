import Test262TemporalOffsetMismatchReadBag

/-!
An explicit reject options object has three ordered reads. For compare
only the second failing position requires a copy of the first operand.
Instance calls use the branded receiver and its inherited member.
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

open TemporalPrecision (Bag Seen)
open TemporalTypes (Stored)
open TemporalInvalid (Caught)

def rejectBag : Bag := .literal [(.offset,.primitive (.text (ascii "reject")))]

def Explicit (r : Realm) (fn : ObjectId) (w u : World S) :=
  let id := w.heap.nodes.length
  u = w.push (rejectBag.object r fn) none ∧
    Seen u id rejectBag .disambiguation ∧ rejectBag.lookup .disambiguation = .undef ∧
    Seen u id rejectBag .offset ∧ rejectBag.lookup .offset = .primitive (.text (ascii "reject")) ∧
    Options.read false (ascii "reject") .offset = .next ∧
    Seen u id rejectBag .overflow ∧ rejectBag.lookup .overflow = .undef

theorem explicit (h : Home r te fn b w) :
    ∃ t, Explicit r fn w t ∧ w.extendsHeap t := by
  obtain ⟨_,node,_,ext⟩ := World.push_state w (rejectBag.object r fn) none
  have obs := TemporalPrecision.visible (h.options.more ext) node
  exact ⟨_,⟨rfl,obs _,rfl,obs _,rfl,by decide,obs _,rfl⟩,ext⟩

def Peer (r : Realm) (i : ObjectId) (w : World S) :=
  ∃ pt, Held r w pt i ∧ pt.payload.family = .zonedDateTime ∧ pt.payload.valid = true

theorem Peer.more (x : Peer r i w) (e : w.extendsHeap t) : Peer r i t := by
  obtain ⟨p,h,eq⟩ := x
  exact ⟨p,h.more e,eq⟩

theorem Peer.ready (x : Peer r i w) : Ready r w .zonedDateTime i := by
  obtain ⟨_,h,eq,_⟩ := x
  exact eq ▸ h.ready

def Copy (r : Realm) (i : ObjectId) (w t : World S) :=
  ∃ pt j, Held r w pt i ∧ Created r w pt j t ∧ Held r t pt j ∧ i ≠ j

theorem copy (h : Peer r i w) : ∃ t, Copy r i w t ∧ w.extendsHeap t := by
  obtain ⟨pt,held,_,valid⟩ := h
  obtain ⟨j,t,made,new,ext⟩ := TemporalRound.create r w valid
  refine ⟨_,⟨_,_,held,made,new,?_⟩,ext⟩
  intro eq
  obtain ⟨_,_,_,_,node⟩ := held.ready
  rw [eq,made.2.2.1] at node
  cases node

def Started (r : Realm) (a : Action) (fn i k : ObjectId) (later : Bool) (w t : World S) : Prop :=
  match a with
  | .create => if later then Explicit r fn w t else w = t
  | .compare => if later then Copy r i w t else w = t
  | other => w = t ∧ other.site.op.proto = true ∧ TemporalInvalid.MemberLookup r other.site w i ∧
    TemporalInvalid.Enters other.site w i [.object k]

theorem started (h : Home r te fn (.zoned a) w) (bound : a ≠ .create → Peer r i w)
    (k : ObjectId) (late : Bool) :
    ∃ t, Started r a fn i k late w t ∧ w.extendsHeap t := by
  cases a with
  | create => cases late with
    | false => exact ⟨_,rfl,World.unchanged _⟩
    | true => exact explicit h
  | compare => cases late with
    | false => exact ⟨_,rfl,World.unchanged _⟩
    | true => exact copy (bound (by decide))
  | _ =>
    have recv := (bound (by decide)).ready
    exact ⟨_,⟨rfl,rfl,TemporalInvalid.Ready.method recv h.global.site rfl,
      TemporalInvalid.enters recv _⟩,World.unchanged _⟩

end JsProof.Test262.TemporalOffsetMismatch

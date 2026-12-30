import Test262TemporalShorthandOptions

/-!
The receiver passes the internal slot check before the string is
copied into a fresh options object. The model preserves the receiver
across all allocations, including a successful rounding result.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShorthand
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Live Site MemberLookup Enters)
open TemporalPrecision (Pristine Bag Seen)
open TemporalOptions (fieldKey)
open TemporalStringPrecision (Bound bound)
open TemporalLex (Reader take word string arrow)
open Objects.Temporal.Options (Measure Group Field)
open Resolution (singular plural names guard_true)
open TemporalInvalid (Op)
open TemporalRoundUnits (Added)

variable {S : Type}

inductive Delivered (p : Point) (w : World S) : Result → V → World S → Prop where
  | object :
      Created realm w ⟨y,p.offset⟩ k t →
      Held realm t ⟨y,p.offset⟩ k →
      Delivered p w (.object y) (.object k) t
  | number : Delivered p w (.number n) (.primitive (.number n)) w

structure Call (strict : Bool) (q : Shape) (p : Point) (w : World S) (i : ObjectId)
    (out : V) (z : World S) : Prop where
  input : Held realm w p i
  resolved : TemporalBuiltin.Resolved strict w.heap realm.root realm.fn
    (q.site p.payload.family).target
  callable : realm.calls realm.fn = true
  method : MemberLookup realm (q.site p.payload.family) w i
  brand : Enters (q.site p.payload.family) w i [argument]
  body : ∃ j t r, Added w q.options j t ∧ w.extendsHeap t ∧
    t.internal i = some p.payload ∧ Observed q p t j ∧ Answer q p r ∧
    Delivered p t r out z
  held : Held realm z p i

variable {p : Point} {q : Shape} {i : ObjectId} {w t z : World S} {r : Result}

theorem deliver (w : World S) (a : Answer q p r) :
    ∃ out z, Delivered p w r out z ∧ w.extendsHeap z := by
  cases r with
  | number _ => exact ⟨_,_,.number,World.unchanged _⟩
  | object y =>
    obtain ⟨k,z,made,held,ext⟩ := TemporalRound.create realm w (p := ⟨y,p.offset⟩) a.valid
    exact ⟨_,_,.object made held,ext⟩

theorem called (strict : Bool) (h : Held realm w p i)
    (live : Live realm (q.site p.payload.family) w) (ok : Answer q p r) :
    ∃ out z, Call strict q p w i out z ∧ w.extendsHeap z := by
  obtain ⟨fresh,node,plain,wt⟩ := World.push_state w q.options none
  obtain ⟨out,z,result,tz⟩ := deliver (w.push q.options none) ok
  have ext := World.append wt tz
  have proto : (q.site p.payload.family).op.proto = true := by cases q <;> rfl
  exact ⟨_,_,⟨h,live.resolved strict,live.callable,TemporalInvalid.Ready.method h.ready live proto,
    TemporalInvalid.enters h.ready _,
    ⟨_,_,_,⟨fresh,⟨rfl,rfl⟩,node,plain⟩,wt,(h.more wt).slot,observed ok node,ok,result⟩,
    h.more ext⟩,ext⟩

end JsProof.Test262.TemporalShorthand

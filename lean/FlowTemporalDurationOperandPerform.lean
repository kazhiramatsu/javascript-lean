import FlowTemporalDurationOperandPrepare

/-!
Copy the argument from its internal slot, then apply the duration operation.
The result allocation and final reads are separate from both conversions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationOperandComposition
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (key V)
open TemporalInvalid (Realm Site)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open TemporalShiftSeriesComposition (make make_iff stored stored_iff verify verify_iff Frame
  combine stationary allocation_frame)
variable {S : Type} {sys : Machine S} {r : Realm} {s : Site} {w t u z h : World S}
  {f : Family} {i j a b : ObjectId} {x y : Payload} {d : Duration} {value : V}
  {strict helper sub first : Bool} {text : Text} {n : Int} {name : String}
open TemporalDurationString (Make Stored Ambient Expect Observed Converted)
open TemporalDurationOperand
variable {act : Action} {p : TemporalDurationOperand.Program}

open TemporalDurationGraphComposition (copy copied_iff)
variable {input : Input}

def finish (r : Realm) (sub : Bool) (x : Payload) (d : Duration)
    (a b : ObjectId) : Code S (Payload × ObjectId) :=
  (pick (DurationTime.shift x sub d)).bind fun y =>
    (make r y).bind fun j =>
      seq (stored r a x) <| seq (stored r b (.duration d)) <|
        seq (ensure (decide (a ≠ j ∧ b ≠ j))) (.done (y,j))

structure Finished (r : Realm) (sub : Bool) (x : Payload) (d : Duration)
    (a b : ObjectId) (w : World S) (y : Payload) (j : ObjectId) (t : World S) : Prop where
  shift : DurationTime.Shift sub d x y
  created : Make r w y j t
  receiver : Stored r t a x
  operand : Stored r t b (.duration d)
  fresh : a ≠ j ∧ b ≠ j

theorem finish_iff : Flow.Runs sys (finish r sub x d a b) w (y,j) t ↔
    Finished r sub x d a b w y j t := by
  rw [finish,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,read,rest⟩
    obtain ⟨hit,rfl⟩ := pick_iff.mp read
    obtain ⟨_,_,made,rest⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨_,recv,rest⟩ := seq_iff.mp rest
    obtain ⟨receiver,rfl⟩ := stored_iff.mp recv
    obtain ⟨_,operand,rest⟩ := seq_iff.mp rest
    obtain ⟨seen,rfl⟩ := stored_iff.mp operand
    obtain ⟨diff,done⟩ := test_step.mp rest
    cases done
    exact ⟨TemporalDurationMath.shift_iff.mp hit,make_iff.mp made,receiver,seen,
      of_decide_eq_true diff⟩
  · intro h
    exact ⟨_,_,pick_iff.mpr ⟨TemporalDurationMath.shift_iff.mpr h.shift,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨_,_,make_iff.mpr h.created,
        seq_iff.mpr ⟨_,stored_iff.mpr ⟨h.receiver,rfl⟩,
          seq_iff.mpr ⟨_,stored_iff.mpr ⟨h.operand,rfl⟩,test_step.mpr
            ⟨decide_eq_true h.fresh,.done⟩⟩⟩⟩⟩

def perform (r : Realm) (d : Duration) :
    Action → Code S (Payload × ObjectId × ObjectId)
  | .copy => (make r (.duration d)).bind fun i =>
      (copy r i).bind fun result => .done (.duration result.1,i,result.2)
  | .shift input sub =>
      (prepare r d input).bind fun base =>
        seq (dispatch r (Action.shift input sub).site base.2.1 base.2.2) <|
          (copy r base.2.2).bind fun arg =>
            (finish r sub base.1 arg.1 base.2.1 arg.2).bind fun result =>
              .done (result.1,base.2.2,result.2)

private theorem copied_payload {other : Duration}
    (made : Make r w (.duration d) i u) (h : Copy r u other i j t) : other = d := by
  cases Option.some.inj (h.input.slot.symm.trans made.created.2.2.2.1)
  rfl

theorem performed_iff :
    Flow.Runs sys (perform r d act) w (y,i,j) t ↔ Performed r d w act y i j t := by
  constructor
  · intro run
    cases act with
    | copy =>
      rw [perform,Flow.Runs.bind_iff] at run
      obtain ⟨_,_,made,tail⟩ := run
      obtain ⟨⟨_,_⟩,_,copied,done⟩ := Flow.Runs.bind_iff.mp tail
      have first := make_iff.mp made
      have second := copied_iff.mp copied
      cases copied_payload first second
      cases done
      exact .copy first second
    | shift input sub =>
      rw [perform,Flow.Runs.bind_iff] at run
      obtain ⟨⟨_,_,_⟩,_,start,tail⟩ := run
      have base := prepare_iff.mp start
      obtain ⟨v,recv,arg⟩ := base.allocated
      obtain ⟨_,entered,tail⟩ := seq_iff.mp tail
      obtain ⟨lookup,gate,rfl⟩ := dispatch_iff.mp entered
      obtain ⟨⟨_,_⟩,_,copied,tail⟩ := Flow.Runs.bind_iff.mp tail
      have duplicate := copied_iff.mp copied
      cases copied_payload arg duplicate
      obtain ⟨⟨_,_⟩,_,returned,done⟩ := Flow.Runs.bind_iff.mp tail
      have out := finish_iff.mp returned
      cases done
      exact .shift base.eval base.valid recv arg base.distinct base.stored lookup gate
        duplicate out.shift out.created out.receiver out.operand out.fresh.1 out.fresh.2
  · intro h
    cases h with
    | copy first second =>
      rw [perform,Flow.Runs.bind_iff]
      exact ⟨_,_,make_iff.mpr first,Flow.Runs.bind_iff.mpr ⟨(_,_),_,copied_iff.mpr second,.done⟩⟩
    | @shift input sub x y a v i u b z j t eval valid recv arg diff source lookup gate
          copy step made left right one two =>
      rw [perform,Flow.Runs.bind_iff]
      exact ⟨(x,a,i),u,prepare_iff.mpr ⟨eval,valid,⟨v,recv,arg⟩,diff,source⟩,
        seq_iff.mpr ⟨u,dispatch_iff.mpr ⟨lookup,gate,rfl⟩,
          Flow.Runs.bind_iff.mpr ⟨(d,b),z,copied_iff.mpr copy,
            Flow.Runs.bind_iff.mpr ⟨(y,j),t,
              finish_iff.mpr ⟨step,made,left,right,one,two⟩,.done⟩⟩⟩⟩

end JsProof.Test262.TemporalDurationOperandComposition

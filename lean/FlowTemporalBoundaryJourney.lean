import FlowTemporalBoundaryObserve

/-!
A journey visits yesterday, applies the amount, checks month clipping,
and then iterates to the first day. Its final day, lexical frame, and
global properties are consequences of the actual progress trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundaryComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TemporalBoundary (Host Entry Source Start variables cursor)
open TopLevel (Env)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i j h id : ObjectId} {k : Nat} {v z out : DateValue} {d : Amount} {src : Source}
  {r : Host} {strict sub back : Bool} {p : Params} {pr : TemporalBoundary.Program}
  {e f g : Env} {ds : List (Entry Amount)} {xs : List (Entry Start)}

open TemporalBoundary (Journey Invoke AssertMinimum Progress)
variable {x y ref : ObjectId} {target : DateValue}

def leg (strict : Bool) (r : Host) (p : Params) (sub back : Bool)
    (i : ObjectId) (v : DateValue) (src : Source) (e : Env)
    (x y : ObjectId) (last : Point) : Plan S :=
  choose fun yesterday => choose fun z =>
    seq (invoke r p sub i v (.literal sub false) x yesterday) <|
    seq (invoke r p sub x yesterday src y z) <|
    seq (minimum r p x y yesterday z) (progress strict r p sub back ⟨y,z,e⟩ last)

theorem leg_iff :
    Pass (leg strict r p sub back i v src e x y ⟨j,out,g⟩) w a u b ↔
    ∃ yesterday z mid base t h,
      Invoke r p sub i v (.literal sub false) w a x yesterday mid base ∧
      Invoke r p sub x yesterday src mid base y z t h ∧
      AssertMinimum r p x y yesterday z t ∧
      Progress strict r p sub back y z e t h j out g u b := by
  rw [leg,choose_iff]
  refine exists_congr fun yesterday => ?_
  rw [choose_iff]
  refine exists_congr fun z => ?_
  constructor
  · intro run
    obtain ⟨mid,base,first,more⟩ := seq_iff.mp run
    obtain ⟨t,h,second,rest⟩ := seq_iff.mp more
    obtain ⟨m,l,check,last⟩ := seq_iff.mp rest
    obtain ⟨clip,rfl,rfl⟩ := minimum_iff.mp check
    exact ⟨mid,base,_,_,invoke_iff.mp first,invoke_iff.mp second,clip,progress_iff.mp last⟩
  · rintro ⟨mid,base,t,h,first,second,clip,last⟩
    exact seq_iff.mpr ⟨mid,base,invoke_iff.mpr first,seq_iff.mpr
      ⟨t,h,invoke_iff.mpr second,seq_iff.mpr
        ⟨t,h,minimum_iff.mpr ⟨clip,rfl,rfl⟩,progress_iff.mpr last⟩⟩⟩

def journey (strict : Bool) (r : Host) (p : Params) (sub back : Bool)
    (i : ObjectId) (v : DateValue) (src : Source) (ref : ObjectId) (target : DateValue)
    (e : Env) (x y : ObjectId) (last : Point) : Plan S :=
  seq (leg strict r p sub back i v src e x y last)
    (observations r p ref last.id target last.date)

theorem journey_iff :
    Pass (journey strict r p sub back i v src ref target e x y ⟨j,out,g⟩) w a u b ↔
      Journey strict r p sub back i v src ref target e w a x y j out g u b := by
  rw [journey,seq_iff]
  constructor
  · rintro ⟨m,h,steps,check⟩
    obtain ⟨seen,rfl,rfl⟩ := observations_iff.mp check
    obtain ⟨_,_,_,_,_,_,one,two,_,last⟩ := leg_iff.mp steps
    exact ⟨leg_iff.mp steps,seen,first_day (advance_iff.mpr last.trace),one.preserved.trans (two.preserved.trans last.kept),
      last.vars,last.locals,last.other⟩
  · intro h
    exact ⟨u,b,leg_iff.mpr h.calls,observations_iff.mpr ⟨h.assertion,rfl,rfl⟩⟩

end JsProof.Test262.TemporalBoundaryComposition

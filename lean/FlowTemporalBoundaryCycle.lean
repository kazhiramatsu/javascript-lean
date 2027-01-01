import FlowTemporalBoundaryJourney

/-!
Evaluate the reference endpoint, the forward journey, then the journey
using the negated duration. A witness supplies the names of intermediate
objects, never their heaps. Preservation of bindings and both input
slots follows from the individual transitions.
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

open TemporalBoundary (Cycle Span Invoke constants)

structure Pair where
  yesterday : ObjectId
  adjusted : ObjectId

structure Round where
  ref : ObjectId
  target : DateValue
  first : Pair
  mid : Point
  second : Pair
  final : ObjectId
  value : DateValue
  locals : Env

def cycle (strict : Bool) (r : Host) (p : Params) (sub : Bool)
    (i : ObjectId) (v : DateValue) (id : ObjectId) (d : Amount) (e g : Env) : Plan S :=
  choose fun q : Round =>
    seq (invoke r p sub i v (.span id d false) q.ref q.target) <|
      seq (journey strict r p sub false i v (.span id d false) q.ref q.target e
        q.first.yesterday q.first.adjusted q.mid) <|
      after (journey strict r p sub true q.mid.id q.mid.date (.span id d true) i v
        q.mid.env q.second.yesterday q.second.adjusted ⟨q.final,q.value,g⟩) fun _ _ =>
        Vars strict e.target (constants q.ref q.first.yesterday q.first.adjusted
          q.second.yesterday q.second.adjusted) q.locals

theorem direct (op : Invoke r p sub i v (.span id d false) w a j z t b) :
    Span r d w id := by
  obtain ⟨_,_,arg,_⟩ := op.call
  cases arg with
  | direct slot => exact slot

theorem cycle_iff : Pass (cycle strict r p sub i v id d e g) w a u b ↔
    Cycle strict r p sub i v id d e w a g u b := by
  rw [cycle,choose_iff]
  constructor
  · rintro ⟨⟨j,y,⟨x1,x2⟩,⟨l,z,f⟩,⟨y1,y2⟩,last,out,localEnv⟩,run⟩
    obtain ⟨t,c,first,more⟩ := seq_iff.mp run
    have op := invoke_iff.mp first
    obtain ⟨mid,base,second,rest⟩ := seq_iff.mp more
    have forward := journey_iff.mp second
    obtain ⟨third,valid⟩ := after_iff.mp rest
    have reverse := journey_iff.mp third
    have keep := op.preserved.trans (forward.kept.trans reverse.kept)
    exact ⟨⟨j,y,t,c,x1,x2,l,z,f,mid,base,y1,y2,last,out,localEnv,op,forward,reverse,
      vars_iff.mp valid⟩,keep.slots op.receiver,(direct op).keep keep.kept,keep,
      reverse.vars,reverse.locals.trans forward.locals,
      fun q a b => (reverse.other q b).trans (forward.other q a)⟩
  · intro h
    obtain ⟨j,y,t,c,x1,x2,l,z,f,mid,base,y1,y2,last,out,localEnv,op,forward,reverse,valid⟩ := h.trace
    exact ⟨⟨j,y,⟨x1,x2⟩,⟨l,z,f⟩,⟨y1,y2⟩,last,out,localEnv⟩,seq_iff.mpr
      ⟨t,c,invoke_iff.mpr op,seq_iff.mpr ⟨mid,base,journey_iff.mpr forward,
        after_iff.mpr ⟨journey_iff.mpr reverse,vars_iff.mpr valid⟩⟩⟩⟩

end JsProof.Test262.TemporalBoundaryComposition

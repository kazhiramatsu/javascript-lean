import Test262TemporalBoundaryProgress

/-!
One side of a round trip. The second call uses the result of the
first as its receiver. The terminal date and the original comparison
object survive all the allocations made by the loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)


open Objects
open GeneratorMeta (key str V)
open TemporalMerge (Calendars At OptionAt Prepared origin prepare put)
open TemporalDay (Extension same grow)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TopLevel (Env)
open TemporalChain (Vars Write)

structure Journey (strict : Bool) (r : Host) (p : Params) (sub back : Bool)
    (i : ObjectId) (v : DateValue) (src : Source) (ref : ObjectId) (target : DateValue)
    (e : Env) (w : World S) (c : Calendars)
    (x y j : ObjectId) (out : DateValue) (g : Env) (u : World S) (a : Calendars) : Prop where
  calls : ∃ yesterday z mid base t b,
    Invoke r p sub i v (.literal sub false) w c x yesterday mid base ∧
    Invoke r p sub x yesterday src mid base y z t b ∧
    AssertMinimum r p x y yesterday z t ∧
    Progress strict r p sub back y z e t b j out g u a
  assertion : Compare r p u a ref j target out
  first : out.place.day = 1
  kept : Extension w c u a
  vars : Vars variables g
  locals : g.locals = e.locals
  other : ∀ q, q ≠ cursor back → g.target.own q = e.target.own q

variable {S : Type} {w t u : World S} {r : Host} {p : Params}
  {c b a : Calendars} {i j id : ObjectId} {v z out : DateValue} {d : Amount}
  {sub back : Bool}
variable {e : Env} {src : Source} {ref : ObjectId} {target : DateValue}

theorem journey (strict back : Bool) (date : p.kind ≠ .yearMonth)
    (vars : Vars variables e) (live : Live r p w) (slot : At r.host p v w c i)
    (arg : src.ready r w) (against : At r.host p target w c ref)
    (leg : Leg p sub v src.amount target out) :
    ∃ x y j g u a, Journey strict r p sub back i v src ref target e w c x y j out g u a := by
  obtain ⟨yesterday,z,h,k,min,path⟩ := leg.calls
  obtain ⟨x,mid,base,first⟩ := invoke live slot (src := .literal sub false) trivial h
  have ready := live.keep first.preserved.kept
  obtain ⟨y,t,b,next⟩ := invoke ready first.slot (Source.keep arg first.preserved.kept) k
  have here := ready.keep next.preserved.kept
  have check := assertMinimum date here next.slot (next.preserved.slots first.slot)
    h.kept k.kept min
  obtain ⟨j,g,u,a,loop⟩ := progress strict back date path vars here next.slot
  have keep := (first.preserved.trans next.preserved).trans loop.kept
  exact ⟨x,y,j,g,u,a,⟨_,_,_,_,_,_,first,next,check,loop⟩,
    compared loop.slot (keep.slots against) leg.reads leg.observed,leg.first,
    keep,loop.vars,loop.locals,loop.other⟩

end JsProof.Test262.TemporalBoundary

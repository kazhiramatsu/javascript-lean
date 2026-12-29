import Test262TemporalDistanceOptions

/-!
The argument copy is a fresh branded date. It keeps its calendar slot
and is created before the first option read. An independent duration
is then allocated. The helper compares every field of that result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDistance
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Store State seek storedDate Scope)
open Options (Measure)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

open TemporalMove (Operand left receiver Receiver)
open TemporalOptions (Request)
open TemporalMerge (put)
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {d : Amount} {i j : ObjectId} {v z : DateValue}
  {strict : Bool} {x : Text} {unit : Measure}

variable {call : Call} {h : Calendars}

structure Copy (r : Host) (c : Context) (z : DateValue) (w : World S) (a : Calendars)
    (j : ObjectId) (t : World S) (b : Calendars) : Prop where
  create : w.create r.prototype (z.payload c.p.kind) = some (j,t)
  allocated : World.Created w r.prototype (z.payload c.p.kind) j t
  new : b = put a j c.p.system
  held : At r.host c.p z t b j

theorem copy (r : Host) (w : World S) (a : Calendars) (ok : Shift.Valid c.p.system c.p.kind z) :
    ∃ j t b, Copy r c z w a j t b ∧ Extension w a t b := by
  obtain ⟨j,t,made,new⟩ := World.created w r.prototype ok.projection.valid
  refine ⟨j,t,put a j c.p.system,⟨made,new,rfl,?_⟩,
    grow new.2.2.2.2.2.2 a c.p.system new.2.1⟩
  obtain ⟨_,_,node,internal,brand,_⟩ := new
  rw [ok.projection.family] at node brand
  exact ⟨node,internal,brand,ite_eq_left rfl⟩

structure Returns (r : Host) (c : Context) (i j : ObjectId) (v z : DateValue)
    (w : World S) (a : Calendars) (call : Call) (d : Amount) (t : World S) (b : Calendars) :
    Prop where
  entered : ∃ opt m id u unit result,
    opt = w.heap.nodes.length ∧ m = w.push (request.bag r.base call.largest) none ∧
    w.heap.node opt = none ∧ m.internal opt = none ∧
    At r.host c.p v m a i ∧ At r.host c.p z m a j ∧
    (∀ next : ObjectId → List V → Heap S → Option (Objects.Outcome S Unit),
      enter m.slots (.require c.p.kind.family) (.object i) [.object j,.object opt] m.heap next =
        next i [.object j,.object opt] m.heap) ∧
    Copy r c z m a id u b ∧ Checked u opt c.p.kind.family call.largest unit ∧
    Difference.Result c.p.system c.p.kind c.sub v z unit d ∧
    TemporalBoundary.NewSpan r.prior d u result t ∧ Span r.prior d t result
  outcome : TemporalHelpers.Matches (.duration d.duration) .duration call.args
  preserved : At r.host c.p v t b i ∧ At r.host c.p z t b j

theorem returns (live : Live r c.p w) (first : At r.host c.p v w a i)
    (second : At r.host c.p z w a j) (va : Shift.Valid c.p.system c.p.kind v)
    (vb : Shift.Valid c.p.system c.p.kind z) (ok : evaluate c v z call = some d) :
    ∃ t b, Returns r c i j v z w a call d t b ∧ Extension w a t b := by
  unfold evaluate at ok
  obtain ⟨unit,settingsOK,ok⟩ := Shift.unpack ok
  obtain ⟨out,gap,ok⟩ := Shift.unpack ok
  obtain ⟨_,exactly,ok⟩ := Shift.unpack ok
  cases ok
  let m := w.push (request.bag r.base call.largest) none
  obtain ⟨new,node,blank,wm⟩ := World.push_state w (request.bag r.base call.largest) none
  obtain ⟨id,u,b,copy,mu⟩ := copy (c := c) r m a vb
  have seen := checked (live.clean.preserved (World.append wm mu.kept))
    (mu.kept.2 _ _ node).1 settingsOK
  have diff := Difference.computed va vb gap
  have good := (Bool.and_eq_true_iff.mp diff.duration).1
  obtain ⟨result,t,span⟩ := TemporalBoundary.newSpan r.prior u (d := d) good
  have keep := (same wm a).trans (mu.trans (same span.kept b))
  have link := first.keep wm
  exact ⟨t,b,⟨⟨_,m,id,u,unit,result,rfl,rfl,new,blank,link,second.keep wm,link.enter _,
    copy,seen,diff,span,span.span⟩,TemporalHelpers.matches_check (Shift.requireTrue exactly),
    keep.slots first,keep.slots second⟩,keep⟩

end JsProof.Test262.TemporalDistance

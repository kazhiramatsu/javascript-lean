import Test262TemporalLunarDeltaDate
import Test262TemporalLunarDeltaRealm

/-!
Create the expected Duration before constructing the date. Resolve add
before evaluating its argument. Calling negated() allocates a third,
distinct Duration and preserves the original instance for the helper.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarDelta
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open Objects.Temporal.Civil.Shift (Amount)
open Objects.Temporal.Options (Measure)
open TemporalMerge (Params)
open TemporalDistance (Host)
open TemporalBoundary (Span NewSpan newSpan)

variable {S : Type} {w t : World S} {r : Host} {p : Params} {fn i : ObjectId}
  {row : Row} {back : Bool} {a b : DateValue}

def operand (r : Host) (d : Amount) (i : ObjectId) (w : World S) (back : Bool)
    (j : ObjectId) (t : World S) :=
  if back then TemporalBoundary.Reversed r.prior d i w j t
  else j = i ∧ t = w

theorem supply (live : Live r fn p w) (src : Span r.prior row.amount w i)
    (proof : Calculation p back row a b) :
    ∃ j t, operand r row.amount i w back j t ∧ w.extendsHeap t ∧
      Span r.prior (row.amount.orient back) t j := by
  cases back with
  | false => exact ⟨_,_,⟨rfl,rfl⟩,World.unchanged w,src⟩
  | true =>
    have h := proof.adjusted.amount
    rw [Amount.allowed,Bool.and_eq_true] at h
    obtain ⟨j,t,made⟩ := TemporalBoundary.reversed live.methods.before src h.1
    exact ⟨j,t,made,made.result.kept,made.result.span⟩

def Built (r : Host) (w : World S) (k : CalendarYear.Kind) (a : DateValue)
    (i : ObjectId) (t : World S) :=
  World.Created w r.prototype (payload k a) i t ∧ t.slots i k.family = true

theorem build (r : Host) (w : World S) {k : CalendarYear.Kind} (ok : (payload k a).valid) :
    ∃ i t, Built r w k a i t ∧ w.extendsHeap t := by
  obtain ⟨i,t,_,made⟩ := World.created w r.prototype ok
  have h := made.2.2.2.2.1
  rw [family] at h
  exact ⟨i,t,⟨made,h⟩,made.2.2.2.2.2.2⟩

def Constructs (strict : Bool) (r : Host) (fn : ObjectId) (p : Params)
    (back : Bool) (row : Row) (w : World S) (i : ObjectId) (t : World S) :=
  ∃ a b u j v k x l,
    Calculation p back row a b ∧
    TemporalBuiltin.Resolved strict w.heap r.root fn (.method "Duration" false "from") ∧
    NewSpan r.prior row.amount w i u ∧
    TemporalBuiltin.Resolved strict u.heap r.root r.factory p.factory ∧
    Built r u p.kind a j v ∧
    TemporalBuiltin.Resolved strict v.heap r.root r.add (.method p.kind.family.name true "add") ∧
    operand r row.amount i v back k x ∧
    Span r.prior (row.amount.orient back) x k ∧
    x.slots j p.kind.family = true ∧
    Built r x p.kind b l t ∧ t.slots j p.kind.family = true

theorem keepsSlot {v : Payload} (start : World.Created w r.prototype v i t)
    {z : World S} (ex : t.extendsHeap z) : z.slots i v.family = true := by
  obtain ⟨_,slot⟩ := ex.2 _ _ start.2.2.1
  rw [World.slots,slot,start.2.2.2.1]
  exact decide_eq_true rfl

theorem construct (strict : Bool) (live : Live r fn p w) (proof : Calculation p back row a b) :
    ∃ i t, Constructs strict r fn p back row w i t ∧ w.extendsHeap t ∧
      Span r.prior row.amount t i := by
  have valid := proof.duration
  rw [Amount.allowed,Bool.and_eq_true] at valid
  obtain ⟨i,u,d⟩ := newSpan r.prior w valid.1
  obtain ⟨j,v,date,kept⟩ := build r u proof.input
  have lv := (live.keep d.kept).keep kept
  obtain ⟨k,x,arg,step,span⟩ := supply lv (d.span.keep kept) proof
  obtain ⟨l,t,last,pres⟩ := build r x proof.output
  have both := World.append step pres
  refine ⟨i,t,⟨a,b,u,j,v,k,x,l,proof,live.resolve strict,d,
    (live.keep d.kept).methods.before.fields.live.lookup strict,date,
    (lv.methods.before.resolved strict false).1,arg,span,?_,last,?_⟩,
    World.append d.kept (World.append kept both),d.span.keep (World.append kept both)⟩
  · have h := keepsSlot date.1 step
    rw [family] at h
    exact h
  · have h := keepsSlot date.1 both
    rw [family] at h
    exact h

end JsProof.Test262.TemporalLunarDelta

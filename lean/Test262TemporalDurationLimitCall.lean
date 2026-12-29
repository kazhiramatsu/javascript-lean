import Test262TemporalDurationLimitEnter

/-!
Each invocation evaluates the arguments, fails during duration
validation independently of any continuation, and produces a fresh
RangeError with the expected constructor. Both comparison calls see the
same pair even though the first call has allocated a new exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationLimit
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared)
open TemporalDurationReject (Fields Argument Pristine Prepared Rejected)
open TemporalTypes (Available Literal Walk)

structure Assertion (strict : Bool) (r : Realm) (m : Use) (i : ObjectId) (arg : Source)
    (v : V) (pos : Option Bool) (w t : World S) : Prop where
  method : TemporalBuiltin.Resolved strict w.heap r.root r.fn m.site.target
  callable : r.calls r.fn = true
  body : ∃ u d, Enter r i v w m pos u ∧ Fails u arg v d ∧
    (∀ k, create r u d k = TemporalInvalid.raiseRange r u) ∧ TemporalInvalid.Caught r u t

variable {S : Type} {w t u : World S} {r : Realm} {fn i j : ObjectId}
  {arg : Source} {v : V} {row : Row} {ys : List Row}
variable {m : Use} {pos : Option Bool} {strict : Bool}

theorem assertion (strict : Bool) (h : Active r fn i m w)
    (ready : Prepared r fn w arg.input v) (bad : banned arg = true) (atPos : pos ∈ m.calls) :
    ∃ t, Assertion strict r m i arg v pos w t ∧ w.extendsHeap t := by
  obtain ⟨u,entered,ext⟩ := enter v h atPos
  obtain ⟨d,fail⟩ := fails (h.later ext).clean (ready.later ext) bad
  obtain ⟨t,ex,more⟩ := TemporalInvalid.caught (h.later ext).live
  exact ⟨_,⟨h.live.resolved strict,h.live.callable,u,d,entered,fail,fail.stops r,ex⟩,
    World.append ext more⟩

inductive Assertions (strict : Bool) (r : Realm) (m : Use) (i : ObjectId) (arg : Source)
    (v : V) : World S → List (Option Bool) → World S → Prop where
  | done {a} : Assertions strict r m i arg v a [] a
  | more {a b c p ps} : Assertion strict r m i arg v p a b →
      Assertions strict r m i arg v b ps c → Assertions strict r m i arg v a (p::ps) c

theorem assertions (strict : Bool) (h : Active r fn i m w)
    (ready : Prepared r fn w arg.input v) (bad : banned arg = true)
    {ps} (sub : ps ⊆ m.calls) :
    ∃ t, Assertions strict r m i arg v w ps t ∧ w.extendsHeap t := by
  induction ps generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons p ps ih =>
    obtain ⟨u,first,ext⟩ := assertion strict h ready bad (sub (.head _))
    obtain ⟨t,rest,more⟩ := ih (h.later ext) (ready.later ext) (fun _ x => sub (.tail _ x))
    exact ⟨_,.more first rest,World.append ext more⟩

def Visit (strict : Bool) (r : Realm) (m : Use) (i : ObjectId) (row : Row) (y : V)
    (w t : World S) :=
  ∃ j x, y = .object j ∧ Destructure w j x (label row) ∧
    Assertions strict r m i row.arg x w m.calls t

theorem visit (strict : Bool) (h : Active r fn i m w) (ready : Unpack r fn w row v)
    (bad : banned row.arg = true) :
    ∃ t, Visit strict r m i row v w t ∧ w.extendsHeap t := by
  obtain ⟨x,j,view,prepared,items⟩ := ready
  obtain ⟨t,run,ext⟩ := assertions strict h prepared bad (List.Subset.refl m.calls)
  exact ⟨_,⟨j,x,view,destructure items,run⟩,ext⟩

end JsProof.Test262.TemporalDurationLimit

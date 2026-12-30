import Test262TemporalRoundUnitsBag

/-!
A rounding call receives the actual string or bag. The stored
result has the original offset and the computed payload, and cannot
alias any earlier live receiver or result.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundUnits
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

structure Context (r : Realm) (fn : ObjectId) (p : Point) (i : ObjectId) (w : World S) : Prop where
  live : Live r p.site w
  clean : Pristine r fn w
  input : Held r w p i

structure Call (strict : Bool) (r : Realm) (fn : ObjectId) (p : Point) (i : ObjectId)
    (short : Bool) (x : Text) (w : World S) (y : Payload) (k : ObjectId) (z : World S) : Prop where
  input : Held r w p i
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target
  callable : r.calls r.fn = true
  method : MemberLookup r p.site w i
  body : ∃ j t, Argument r fn p i x w short j t ∧ w.extendsHeap t ∧
    t.internal i = some p.payload ∧ Reads t j x ∧ Answer p x y ∧ Created r t ⟨y,p.offset⟩ k z
  result : Held r z ⟨y,p.offset⟩ k

variable {S : Type} {r : Realm} {p : Point} {i j k fn : ObjectId} {x : Text}
  {w t z : World S} {y : Payload} {strict : Bool} {u : Measure}
variable {short : Bool}

theorem Context.keep (ctx : Context r fn p i w) (ext : w.extendsHeap t) : Context r fn p i t :=
  ⟨ctx.live.preserved ext,ctx.clean.more ext,ctx.input.more ext⟩

theorem call (strict short : Bool) (ctx : Context r fn p i w) (ok : Answer p x y) :
    ∃ k z, Call strict r fn p i short x w y k z ∧ w.extendsHeap z := by
  obtain ⟨j,t,arg,seen,wt⟩ := prepare short ctx.clean ctx.input x
  obtain ⟨k,z,made,held,tz⟩ := TemporalRound.create r t (p := ⟨y,p.offset⟩) ok.valid
  have lookup := TemporalInvalid.Ready.method (s := p.site) ctx.input.ready ctx.live rfl
  exact ⟨_,_,⟨ctx.input,ctx.live.resolved strict,ctx.live.callable,lookup,
    ⟨j,t,arg,wt,(ctx.input.more wt).slot,seen,ok,made⟩,held⟩,World.append wt tz⟩

theorem Call.fresh {prev : Point} (c : Call strict r fn p i short x w y k z)
    (before : Held r w prev j) : j ≠ k := by
  obtain ⟨_,_,_,wt,_,_,_,made⟩ := c.body
  obtain ⟨_,_,_,_,node⟩ := (before.more wt).ready
  intro eq
  have fresh := made.2.2.1
  rw [← eq,node] at fresh
  cases fresh

end JsProof.Test262.TemporalRoundUnits

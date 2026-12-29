import Test262TemporalDurationInfinityArgument

/-!
Each callback resets its local counter. The first error is thrown
with the state returned by valueOf. Allocating and observing the
RangeError preserves that state. No continuation for a later field,
an overflow read or arithmetic can run on this path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationInfinity
open Objects Objects.Temporal
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean)
open TemporalInfinity (Sign Supply Holds Fetch entry overflow)

open NumberCounter (State tracked)
open TemporalFraction (Context)
open TemporalInvalid (Caught Enters raiseRange)

def scope (w : World S) (st : State) : World State :=
  ⟨tracked w st,w.internal,w.symbol⟩

variable {S : Type} {w t u : World S} {r : Realm} {s : Site} {p : Program}
  {i j : ObjectId} {k : Part} {v : V} {sign : Sign} {strict : Bool}
  {sym : SymbolId} {probe : Option NumberCounter.Method} {opt : Option Text}

theorem relabel (h : Live r s w) (st : State) : Live r s (scope w st) :=
  ⟨h.first,h.second,h.method,h.callable,h.error⟩

theorem caught_scope (live : Live r s w) (caught : Caught r w t) (st : State) :
    Caught r (scope w st) (scope t st) := by
  obtain ⟨z,⟨j,raised,rest⟩,_⟩ := TemporalInvalid.caught (relabel live st)
  obtain ⟨i,eq,_⟩ := caught
  have tEq : (raiseRange r w).2 = t := congrArg Prod.snd eq
  have zEq : (raiseRange r (scope w st)).2 = z := congrArg Prod.snd raised
  have same : z = scope t st := by
    rw [← zEq,← tEq]
    rfl
  rw [same] at raised rest
  exact ⟨j,raised,rest⟩

def Post (probe : Option NumberCounter.Method) (t : World State) : Prop :=
  match probe with
  | none => True
  | some _ => t.heap.extra.binding = Number.ofNat 1 ∧ t.heap.extra.entries = 1

structure Rejects (r : Realm) (sym : SymbolId) (sign : Sign) (probe : Option NumberCounter.Method)
    (w t : World S) (st : State) : Prop where
  conversion : Converted sign sym w probe st
  immediate : ∀ rest, TemporalFraction.gate r (scope w st) sign.number rest =
    raiseRange r (scope w st)
  caught : Caught r (scope w st) (scope t st)

theorem Rejects.result (h : Rejects r sym sign probe w t st) : Post probe (scope t st) := by
  cases probe with
  | none => trivial
  | some q => exact h.conversion.exact

structure Attempt (strict : Bool) (r : Realm) (sym : SymbolId) (p : Program) (i : ObjectId)
    (probe : Option NumberCounter.Method) (opt : Option Text) (k : Part)
    (w t : World S) : Prop where
  resolves : TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target
  callable : r.calls r.fn = true
  member : p.site.op.proto = true → TemporalInvalid.MemberLookup r p.site w i
  called : ∃ j more u st,
    Produces r k (input p.sign probe) opt w j more u ∧
    (p.site.op.proto = true → Enters p.site u i (.object j :: more)) ∧
    Fetch u j [] k (input p.sign probe) durationKeys ∧
    Rejects r sym p.sign probe u t st ∧ Post probe (scope t st)

theorem attempt (strict : Bool) (opt : Option Text) (ok : Checked p)
    (h : Context r p.subject i w) (ready : Prepared p.sign sym w probe) (mem : k ∈ p.keys) :
    ∃ t, Attempt strict r sym p i probe opt k w t ∧ w.extendsHeap t := by
  obtain ⟨j,more,u,bag,ext⟩ := produce r w k (input p.sign probe) opt
  have cur := h.preserved ext
  obtain ⟨st,run⟩ := convert (ready.later ext)
  obtain ⟨t,got,last⟩ := TemporalInvalid.caught cur.live
  have outcome : Rejects r sym p.sign probe u t st :=
    ⟨run,cutoff _ _ _,caught_scope cur.live got st⟩
  exact ⟨_,⟨h.live.resolved strict,h.live.callable,
    fun yes => (h.ready yes).method h.live yes,_,_,_,_,bag,
    (fun yes => TemporalInvalid.enters (cur.ready yes) _),
    TemporalInfinity.fetch bag.2.2.2 cur.clean (ok.1.all _ mem),
    outcome,outcome.result⟩,World.append ext last⟩

end JsProof.Test262.TemporalDurationInfinity

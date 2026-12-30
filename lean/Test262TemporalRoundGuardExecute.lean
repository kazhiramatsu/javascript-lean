import Test262TemporalRoundGuardArguments

/-!
Check the thrown object in the current realm. On success, allocate a
fresh object with the derived payload, keep the receiver's time zone
offset, then perform the prototype test on the post-allocation heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundGuard
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready)
open TemporalTypes (Global TypeErrorInfo Fault)
open TemporalPrecision (Bag Pristine Seen)
open TemporalRound (Point Held Created)
open Objects.Temporal.RoundGuard (Fields Settings Decision Problem Edge)
open Objects.Temporal.Options (Measure Field)
open TemporalTransfer (Bound bound)
variable {S : Type} {r : Realm} {e : TypeErrorInfo} {f : Family}
  {w t u z : World S} {p : Point} {i j fn : ObjectId} {strict : Bool}
  {a : Source} {b : Bag} {q : Query} {o : Fields} {s : Settings}

inductive Outcome (r : Realm) (e : TypeErrorInfo) (p : Point) (s : Settings)
    (t : World S) : Expect → World S → Prop
  | outside {edge : Edge} {u : World S} :
      RoundGuard.Calculated s p.offset p.payload (.range edge) →
      TemporalTypes.Caught r e t u .range → Outcome r e p s t (.throws .range) u
  | success {v : Payload} {j : ObjectId} {u : World S} : RoundGuard.Calculated s p.offset p.payload (.normal v) →
      Created r t ⟨v,p.offset⟩ j u → Held r u ⟨v,p.offset⟩ j →
      TemporalInstance.Tested r u p.payload.family j → Outcome r e p s t .instance u

theorem outcome {expect : Expect} (h : Home r e fn p.payload.family t)
    (ok : (RoundGuard.stage s p.offset p.payload).any (accepts expect) = true) :
    ∃ u, Outcome r e p s t expect u ∧ t.extendsHeap u := by
  obtain ⟨v,hit,good⟩ := TemporalTransfer.some_hit ok
  have computed := RoundGuard.calculated hit
  cases v with
  | range edge =>
    have err : expect = .throws .range := by
      cases expect with
      | «instance» => cases good
      | throws fault => cases fault <;> first | rfl | cases good
    subst expect
    obtain ⟨u,catcher,ext⟩ := TemporalTypes.caught h.ready .range
    exact ⟨u,.outside computed catcher,ext⟩
  | normal value =>
    cases expect with
    | throws => cases good
    | «instance» =>
      obtain ⟨valid,same⟩ := computed.normal
      obtain ⟨j,u,made,held,ext⟩ := TemporalRound.create (p := ⟨value,p.offset⟩) r t valid
      obtain ⟨_,_,_,_,node⟩ := held.ready
      change u.heap.node j = some {prototype := some (r.prototype value.family)} at node
      rw [same] at node
      exact ⟨u,.success computed made held (TemporalInstance.tested (h.keep ext).ready.site h.ctor node),ext⟩

inductive Ended (r : Realm) (e : TypeErrorInfo) (p : Point) (j : ObjectId) (t : World S)
    (b : Bag) : Expect → World S → Prop
  | empty {u : World S} : b.supplied = false → (args j b = [] ∨ args j b = [.undef]) →
      TemporalTypes.Caught r e t u .type → Ended r e p j t b (.throws .type) u
  | invalid {o : Fields} {problem : Problem} {u : World S} : b.supplied = true → config b = some o →
      Trace t j b (order (.reject problem)) →
      RoundGuard.Inspected p.payload.family o (.reject problem) →
      TemporalTypes.Caught r e t u .range → Ended r e p j t b (.throws .range) u
  | checked {o : Fields} {s : Settings} {expect : Expect} {u : World S} : b.supplied = true → config b = some o →
      Trace t j b (order (.ready s)) → RoundGuard.Inspected p.payload.family o (.ready s) →
      Outcome r e p s t expect u → Ended r e p j t b expect u

theorem finish (h : Home r e fn p.payload.family t) (arg : Argument r fn q.arg w j t)
    (ok : q.valid p = true) : ∃ u, Ended r e p j t q.arg q.expect u ∧ t.extendsHeap u := by
  rw [Query.valid] at ok
  cases supplied : q.arg.supplied with
  | false =>
    rw [supplied,ite_eq_right (by decide)] at ok
    have err : q.expect = .throws .type := by
      cases c : q.expect <;> rw [c] at ok
      · rename_i fault
        cases fault <;> first | rfl | cases ok
      · cases ok
    rw [err]
    obtain ⟨u,catcher,ext⟩ := TemporalTypes.caught h.ready .type
    exact ⟨u,.empty supplied (arg.empty supplied) catcher,ext⟩
  | true =>
    rw [ite_eq_left supplied] at ok
    obtain ⟨o,hit,good⟩ := TemporalTransfer.some_hit ok
    have read := trace (arg.prepared supplied).2.2
    have ins := RoundGuard.inspected p.payload.family o
    cases result : RoundGuard.decideBag p.payload.family o with
    | reject problem =>
      rw [result] at good ins
      have err : q.expect = .throws .range := by
        unfold acceptDecision at good
        cases c : q.expect <;> rw [c] at good
        · rename_i fault
          cases fault <;> first | rfl | cases good
        · cases good
      rw [err]
      obtain ⟨u,catcher,ext⟩ := TemporalTypes.caught h.ready .range
      exact ⟨u,.invalid supplied hit (read _) ins catcher,ext⟩
    | ready s =>
      rw [result] at good ins
      obtain ⟨u,ended,ext⟩ := outcome (s := s) (expect := q.expect) h good
      exact ⟨u,.checked supplied hit (read _) ins ended,ext⟩

def Call (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (p : Point) (i : ObjectId) (q : Query) (w u : World S) :=
  ∃ j t, Began strict r fn p i w q.arg j t ∧ Ended r e p j t q.arg q.expect u

theorem call (strict : Bool) (h : Home r e fn p.payload.family w) (base : Held r w p i)
    (ok : q.valid p = true) : ∃ u, Call strict r e fn p i q w u ∧ w.extendsHeap u := by
  obtain ⟨j,t,began,wt⟩ := beginCall strict h base q.arg
  obtain ⟨u,done,tu⟩ := finish (h.keep wt) began.supplied ok
  exact ⟨u,⟨j,t,began,done⟩,World.append wt tu⟩

end JsProof.Test262.TemporalRoundGuard

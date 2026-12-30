import Test262TemporalTimeDesignatorBindings

/-!
Follow array creation, the initial length read, each indexed read and
every call. The first loop is complete before the second helper is
invoked. The same constructor binding survives both callbacks.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTimeDesignator
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (key V ascii)
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Op text)
open TemporalText (Expect Bound Returned)
open TemporalLeap (Entered Copies)
open TemporalInfinity (Sequence)
open Objects.Temporal.TimeDesignator (Verdict classify classified Derivation)

variable {S : Type} {w t u : World S} {r : Realm} {s : Site}
  {b : Option Fixture} {i : ObjectId} {x : Text} {a : Action}
  {p : Program} {helpers strict : Bool}

def Run (strict : Bool) (r : Realm) (s : Site) (b : Option Fixture)
    (i : ObjectId) (w t : World S) : Scenario → Prop
  | .single x xs => TemporalTransfer.Bound strict "arg" (text x) ∧
      trial strict r s b i xs x w t
  | .list args xs => TemporalInfinity.ForEach r text (trial strict r s b i xs) args w t
  | .mixed xs ys zs rest => ∃ u, TemporalInfinity.ForEach r text
      (Mixed strict r s b i xs ys zs) difficult w u ∧
      TemporalInfinity.ForEach r text (trial strict r s b i rest) distinct u t

theorem run (strict : Bool) (live : Live r s w) (permit : enabled s = true)
    (peer : Bound r w s b i) {sc : Scenario} (ok : sc.check s b = true) :
    ∃ t, Run strict r s b i w t sc ∧ w.extendsHeap t := by
  cases sc with
  | single x xs =>
    obtain ⟨t,seq,ext⟩ := trials strict live permit peer (xs := xs) (x := x) ok
    exact ⟨t,⟨TemporalTransfer.bound _ _ _,seq⟩,ext⟩
  | list args xs =>
    rw [Scenario.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact TemporalInfinity.loop r true text
      (fun _ mem _ ext => trials strict (live.preserved ext) permit
        (peer.preserved ext) (TemporalZone.each_valid ok.2 mem)) ok.1.2
  | mixed xs ys zs rest =>
    rw [Scenario.check,Bool.and_eq_true] at ok
    have start : TemporalInfinity.Along (Mixed strict r s b i xs ys zs) difficult w := by
      intro x mem u ext
      have result := TemporalZone.each_valid ok.1 mem
      exact mixed strict (live.preserved ext) permit (peer.preserved ext) result
    obtain ⟨u,one,wu⟩ := TemporalInfinity.loop r true text start (by decide)
    have finish : TemporalInfinity.Along (trial strict r s b i rest) distinct u := by
      intro x mem v ext
      have total := World.append wu ext
      exact trials strict (live.preserved total) permit (peer.preserved total)
        (TemporalZone.each_valid ok.2 mem)
    obtain ⟨t,two,ut⟩ := TemporalInfinity.loop r true text finish (by decide)
    exact ⟨t,⟨u,one,two⟩,World.append wu ut⟩

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) :=
  ∃ i u, TemporalInvalid.Setup r w p.binding i u ∧
    Run strict r p.site p.binding i u t p.scenario ∧ w.extendsHeap t

structure Verified (helpers strict : Bool) (p : Program) : Prop where
  enabledSite : enabled p.site = true
  harness : p.scenario.helper = helpers
  runs : ∀ {S : Type} {r : Realm} {w : World S}, Live r p.site w →
    ∃ t, Executed strict r p w t

theorem verified (ok : check helpers p = true) (strict : Bool) : Verified helpers strict p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨permit,init⟩,harness⟩,checks⟩ := ok
  refine ⟨permit,harness,?_⟩
  intro S r w live
  obtain ⟨i,u,setup,peer,wu⟩ := TemporalText.bound r w init
  obtain ⟨t,body,ut⟩ := run strict (live.preserved wu) permit peer checks
  exact ⟨t,i,u,setup,body,World.append wu ut⟩

theorem realized (h : Verified helpers strict p) :
    ∃ t, Executed strict TemporalInvalid.Example.realm p (TemporalInvalid.Example.world p.site) t :=
  h.runs (TemporalInvalid.Example.live _)

end JsProof.Test262.TemporalTimeDesignator

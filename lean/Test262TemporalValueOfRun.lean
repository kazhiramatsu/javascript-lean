import Test262TemporalValueOfCoercion

/-!
Repeated assertions start in the preceding post-state. Reference
equality preserves the entire world. Each TypeError assertion uses
the fresh exception and reads its constructor in the calling realm.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalValueOf
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalInvalid (Realm Ready)
open TemporalLex (Reader take word string endTest arrow)

variable {S : Type} {r : Realm} {e : Extra} {f : Family} {w t u : World S}
  {ns ks : Names} {env env' : Env} {i : ObjectId} {p : Program} {strict : Bool}

def Observed (r : Realm) (e : Extra) (f : Family) (env : Env) (w : World S)
    (q : Probe) (t : World S) : Prop :=
  match q with
  | .explicit x => Ready r w f (env x) ∧ Fails r e w (env x) t
  | .order op x y => Ready r w f (env x) ∧ Ready r w f (env y) ∧
      LessThan r e w (operands (env x) (env y) op) t
  | .equal neg x y expected => Ready r w f (env x) ∧ Ready r w f (env y) ∧
      (decide (env x = env y) != neg) = expected ∧ t = w

theorem observe (live : Live r e f w) (locals : Frame r f ns env w)
    {q : Probe} (ok : q.test ns = true) :
    ∃ t, Observed r e f env w q t ∧ w.extendsHeap t := by
  cases q with
  | explicit x =>
    have ready := locals.ready x (named_iff.mp ok)
    obtain ⟨t,bad,ext⟩ := invoke live ready
    exact ⟨t,⟨ready,bad⟩,ext⟩
  | order op x y =>
    rw [Probe.test] at ok
    obtain ⟨a,b⟩ := of_decide_eq_true ok
    have a := named_iff.mp a
    have b := named_iff.mp b
    obtain ⟨t,bad,ext⟩ := order live (locals.ready x a) (env y) op
    exact ⟨t,⟨locals.ready _ a,locals.ready _ b,bad⟩,ext⟩
  | equal neg x y expected =>
    rw [Probe.test] at ok
    obtain ⟨a,b,result⟩ := of_decide_eq_true ok
    have a := named_iff.mp a
    have b := named_iff.mp b
    refine ⟨w,⟨locals.ready _ a,locals.ready _ b,?_,rfl⟩,World.unchanged _⟩
    rw [locals.compare a b]
    exact result

inductive Trace (r : Realm) (e : Extra) (f : Family) (env : Env) :
    World S → List Probe → World S → Prop where
  | nil {w : World S} : Trace r e f env w [] w
  | step {w t u : World S} {q qs} : Observed r e f env w q t →
      Trace r e f env t qs u → Trace r e f env w (q::qs) u

theorem trace (live : Live r e f w) (locals : Frame r f ns env w) {qs : List Probe}
    (ok : qs.all (Probe.test ns) = true) :
    ∃ t, Trace r e f env w qs t ∧ w.extendsHeap t := by
  induction qs generalizing w with
  | nil => exact ⟨w,.nil,World.unchanged _⟩
  | cons q qs ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,step,ext⟩ := observe live locals one
    obtain ⟨u,tail,more⟩ := ih (live.keep ext) (locals.keep ext) rest
    exact ⟨u,.step step tail,World.append ext more⟩

def Executed (strict : Bool) (r : Realm) (e : Extra) (p : Program) (w t : World S) : Prop :=
  ∃ u env, Initialized strict r p.family w (fun _ => 0) p.bindings u env ∧
    Trace r e p.family env u p.probes t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r e} {w : World S}, Live r e p.family w →
    ∃ t, Executed strict r e p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r e w live
  unfold check at ok
  split at ok
  · cases ok
  rename_i ns ready
  have empty : Frame r p.family [] (fun _ => 0) w :=
    by constructor <;> intro x mem <;> cases mem
  obtain ⟨u,env,decls,locals,ext⟩ := initialized strict live empty ready
  obtain ⟨t,cases,rest⟩ := trace (live.keep ext) locals ok
  exact ⟨t,u,env,decls,cases,World.append ext rest⟩

end JsProof.Test262.TemporalValueOf

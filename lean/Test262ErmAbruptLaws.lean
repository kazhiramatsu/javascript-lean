import Test262ErmAbruptWave

/-!
Unwinding after sync and async declarations, including delayed rejection and FIFO interleaving.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmAbrupt
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)
open ErmState (fire returned)
open ResourceEffect (callback)
open UsingRun (Ticket Saved)
open ResourceEffect (hooks)

inductive Unwinds (body : Nat) (env : Env) : List Entry → Saved → State → Wave → Prop where
  | stop : settle s body (.rejected (.object i)) = some t →
      Unwinds body env [] (.error (.object i)) s ⟨none,t⟩
  | sync {x : Entry} {s : State} : x.source.hint = .sync → inline env r s.world x = some (prior,h) →
      Unwinds body env xs prior {s with world := h} w → Unwinds body env (x::xs) r s w
  | delayed {x : Entry} : x.source.hint = .async → x.source.body.delayed = some msg →
      later body env s r x xs msg = some w → Unwinds body env (x::xs) r s w
  | abrupt {x : Entry} : x.source.hint = .async → x.source.body.delayed = none →
      startCall env s x = some (.inlineError e,t) →
      Resources.combine 39 r (.error e,t.world) = (prior,h) →
      Unwinds body env xs prior {t with world := h} w → Unwinds body env (x::xs) r s w
  | await {x : Entry} : x.source.hint = .async → x.source.body.delayed = none →
      startCall env s x = some (.waitFor slot,t) → pause body env r xs slot none t = some w →
      Unwinds body env (x::xs) r s w

theorem unwind_sound {body env items r s w} (ok : unwind body env items r s = some w) :
    Unwinds body env items r s w := by
  induction items generalizing r s with
  | nil =>
    cases r with
    | ok _ => cases ok
    | error e =>
      cases e <;> try cases ok; done
      obtain ⟨t,done,last⟩ := Assign.bind_some_iff.mp ok
      cases last
      exact .stop done
  | cons x rest ih =>
    rw [unwind] at ok
    cases k : x.source.hint with
    | sync =>
      rw [k] at ok
      obtain ⟨⟨prior,h⟩,now,tail⟩ := Assign.bind_some_iff.mp ok
      exact .sync k now (ih tail)
    | async =>
      rw [k] at ok
      cases d : x.source.body.delayed with
      | some msg =>
        rw [d] at ok
        exact .delayed k d ok
      | none =>
        rw [d] at ok
        obtain ⟨⟨a,t⟩,call,tail⟩ := Assign.bind_some_iff.mp ok
        cases a with
        | inlineError e => exact .abrupt k d call (Prod.ext rfl rfl) (ih tail)
        | waitFor slot => exact .await k d call tail

theorem paused {body env r xs slot late s w}
    (ok : pause body env r xs slot late s = some w) :
    w.resume = some ⟨env,r,slot,xs,late⟩ ∧ subscribe s slot (.dispose body) = some w.state := by
  obtain ⟨_,task,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  exact ⟨rfl,task⟩

theorem resumed {body c s t} (ok : resume body c s = some t) :
    ∃ r u v prior h, fire s (.dispose body) = some (r,u) ∧
      u.jobs.lookup c.slot = some (.settled r) ∧ unpack r = some v ∧
      Resources.combine 39 c.prior (v,u.world) = (prior,h) ∧
      Unwinds body c.env c.rest prior {u with world := h} ⟨none,t⟩ := by
  obtain ⟨⟨r,u⟩,head,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,settled,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,answer,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨saved,q⟩,tail,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,done,last⟩ := Assign.bind_some_iff.mp rest
  cases saved with
  | some _ => cases done
  | none =>
    cases last
    exact ⟨r,u,v,_,_,head,ErmClosed.outcome_iff.mp (gate.mp settled),answer,Prod.ext rfl rfl,
      unwind_sound tail⟩

theorem awakened_error {slot msg s t} (ok : awakened slot msg s = some t) :
    ∃ u i h, fire s (.relay slot) = some (.fulfilled (.scalar (.number .posZero)),u) ∧
    ErmFailure.create u.world msg = some (i,h) ∧
    settle {u with world := h} slot (.rejected (.object i)) = some t := by
  obtain ⟨⟨r,u⟩,head,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,value,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨e,h⟩,err,last⟩ := Assign.bind_some_iff.mp rest
  rw [gate.mp value] at head
  exact ⟨u,e,h,head,err,last⟩

theorem interleaved {body msg s t} {c : Suspension} (late : c.late = some msg)
    (ok : finish true body (some c) s = some t) :
    ∃ u v, awakened c.slot msg s = some u ∧ ResourceQueue.Executes u v ∧
      resume body c v = some t := by
  rw [finish,late] at ok
  obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,second,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨u,v,first,ResourceQueue.step_iff.mp second,last⟩

end JsProof.Test262.ErmAbrupt

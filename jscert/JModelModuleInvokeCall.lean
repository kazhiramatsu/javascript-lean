import FlowDynamicActiveRequest
import Test262DynamicInvoke

/-!
First issue the import, then evaluate the argument list and attempt the
call. A matched synchronous TypeError leaves the submitted request in
the batch. The count returned by the series is the number of successful
assertions, independent of the initial number of promises.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.InvokeCall
open Test262 Test262.DynamicInvoke
open DynamicActive (Batch)
open DynamicActiveComposition (Code capability capability_eq)
open Flow (Runs)
open Flow.Linear (machine effect)

variable {W : Type} {x y : W} {s t : Batch} {p : Probe} {ps : List Probe}
  {n : Nat} {strict : Bool}

def call (i : Nat) (args : Except Nat (List Parameter)) : Code W DynamicInvoke.Completion :=
  .done (invoke (.promise i) args)

def caughtError : DynamicInvoke.Completion → Code W Unit
  | .typeError =>
    Flow.Linear.insist (DynamicOption.sameCtor .type .type) (.done ())
  | _ => .blocked "expected a synchronous TypeError"

def one (p : Probe) : Code W Unit :=
  (capability (.literal p.path) basic.options).bind fun i =>
    (.done (arguments i p.args) : Code W (List Parameter)).bind fun args =>
      (call i (.ok args)).bind caughtError

theorem abrupt {id i} : ¬ Runs machine ((call i (.error id)).bind caughtError) (x,s) () (y,t) := by
  rw [Flow.Linear.runs_iff,Flow.Linear.sequence,call,Flow.Linear.effect]
  intro h
  cases h

theorem one_eq : effect (one p) (x,s) = some ((),x,send s p) := by
  rw [one,Flow.Linear.sequence,capability_eq]
  rfl

theorem one_iff (strict : Bool) : Runs machine (one p) (x,s) () (y,t) ↔
    x = y ∧ Caught strict s p t := by
  rw [Flow.Linear.runs_iff,one_eq]
  constructor
  · intro h
    cases h
    exact ⟨rfl,caught strict s p⟩
  · rintro ⟨rfl,h⟩
    rw [show t = send s p by
      exact congrArg Prod.snd (Option.some.inj
        (h.issued.symm.trans (DynamicActive.dispatched _ _ _)))]

def series : List Probe → Code W Nat
  | [] => .done 0
  | p :: ps => (one p).bind fun _ => (series ps).bind fun n => .done (n+1)

theorem series_eq : effect (series ps) (x,s) = some (ps.length,x,process s ps) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [series,Flow.Linear.sequence,one_eq,Option.bind_eq_bind,Option.bind_some]
    rw [Flow.Linear.sequence,ih]
    rfl

theorem series_iff (strict : Bool) : Runs machine (series ps) (x,s) n (y,t) ↔
    x = y ∧ Asserts strict s ps t n := by
  rw [Flow.Linear.runs_iff,series_eq]
  constructor
  · intro h; cases h; exact ⟨rfl,asserts strict s ps⟩
  · rintro ⟨rfl,h⟩
    induction h with
    | done => rfl
    | @next s p t ps u n c _ ih =>
      have h := (one_iff (x := x) strict).mpr ⟨rfl,c⟩
      rw [Flow.Linear.runs_iff,one_eq] at h
      cases h
      cases ih
      rfl

end JsProof.JSCert.Registered.InvokeCall

import Test262TemporalShiftErrorExecute

/-!
A subsequent step can run only after clearing the log. Reuse threads the same object reference across both exceptions. Rebinding requires a fresh object distinct from the still-live first receiver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftError
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.ShiftError
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live)
open TemporalLex (take Reader word string Tokens)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open GeneratorMeta (key V)
open TemporalObserved (Handles Installed install critical critical_get)
variable {S : Type} {r : Realm} {f : Family} {w u t z : World S} {strict reject sub : Bool}
variable {a i j k h : ObjectId} {x y : Input} {b : Bag} {p : Program} {trial : Trial}
variable {v : Payload} {d : Duration} {es : List Event} {s : Text}
open TemporalBuiltin.Example (box owner)
open TemporalStringPrecision (Bound bound)
variable {e : Env} {q : World S} {n m : ObjectId}

structure Step (strict : Bool) (e : Env) (p : Program) (x : Input) (trial : Trial)
    (reject : Bool) (a h i j : ObjectId) (w t : World S) : Prop where
  run : ∃ k u, Invocation strict e p x trial reject a h i j k w u t ∧
    ∀ log, ∃ err, execute (e.here trial.sub) trial.sub u j k p.bag log =
      some ((.throwValue (.object err),t),log ++ events reject) ∧ u.heap.node err = none
  handles : Handles p.bag p.labels t a h i
  receiver : Held e x t j
  ext : w.extendsHeap t

theorem step (strict : Bool) (ctx : Context e x.family w)
    (handles : Handles p.bag p.labels w a h i) (receiver : Held e x w j)
    (options : Policy p reject) (ok : Condition x trial reject) :
    ∃ t, Step strict e p x trial reject a h i j w t := by
  obtain ⟨k,u,t,call⟩ := invoke strict ctx handles receiver options ok
  exact ⟨_,⟨_,_,call,ordered call options⟩,call.retained,call.source,call.ext⟩

inductive Finish (strict : Bool) (e : Env) (p : Program) (x : Input)
    (reject : Bool) (a h i j : ObjectId) (w : World S) : Next → World S → Prop where
  | done : Finish strict e p x reject a h i j w .endBlock w
  | reuse {t : World S} {trial : Trial} :
      TemporalOverflowRead.Reset (events reject) →
      Step strict e p x trial reject a h i j w t →
      Finish strict e p x reject a h i j w (.reuse trial) t
  | bind {y : Input} {trial : Trial} {u t : World S} {k : ObjectId} :
      TemporalOverflowRead.Reset (events reject) → Defined strict e "instance2" y w k u →
      k ≠ j → Step strict e p y trial reject a h i k u t →
      Finish strict e p x reject a h i j w (.bind y trial) t

theorem finish {next : Next} (strict : Bool) (ctx : Context e x.family w)
    (handles : Handles p.bag p.labels w a h i) (receiver : Held e x w j)
    (options : Policy p reject) (ok : Later x reject next) :
    ∃ t, Finish strict e p x reject a h i j w next t ∧ w.extendsHeap t := by
  cases ok with
  | done => exact ⟨_,.done,World.unchanged _⟩
  | reuse good =>
    obtain ⟨t,call⟩ := step strict ctx handles receiver options good
    exact ⟨_,.reuse options.cleared call,call.ext⟩
  | bind eq good =>
    rw [eq] at ctx
    obtain ⟨k,u,created⟩ := defined strict "instance2" ctx good
    have fresh : k ≠ j := by
      obtain ⟨_,_,_,_,node⟩ := receiver.ready
      obtain ⟨_,_,_,_,_,miss,_⟩ := created.built
      intro same
      rw [same,node] at miss
      cases miss
    obtain ⟨t,call⟩ := step strict (ctx.keep created.ext) (handles.later created.ext)
      created.retained options good
    exact ⟨_,.bind options.cleared created fresh call,World.append created.ext call.ext⟩

end JsProof.Test262.TemporalShiftError

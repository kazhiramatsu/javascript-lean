import ObjectDynamicFunction
import JModelModuleLogic
import FlowLinear

/-!
Evaluate operands from left to right. A failure bypasses every
remaining computation without rolling back the current store. These
plans work for argument evaluation and for the later conversion pass.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.OrderedActions
open Objects.DynamicFunction (Action Ordered visit visit_iff)
open Flow (Runs)
open Flow.Linear (Code machine effect sequence)
variable {W X E A B : Type} {s t u : W}

abbrev Result := Objects.DynamicFunction.Flow

def chain (one : Code W (Result E A)) (next : A → Code W (Result E B)) :
    Code W (Result E B) :=
  one.bind fun
  | .abrupt e => .done (.abrupt e)
  | .ok a => next a

theorem fail {one : Code W (Result E A)} {e : E}
    (bad : Runs machine one s (.abrupt e) t) (next : A → Code W (Result E B)) :
    Runs machine (chain one next) s (.abrupt e) t :=
  Runs.bind_iff.mpr ⟨_,_,bad,.done⟩

theorem success {one : Code W (Result E A)} {next : A → Code W (Result E B)} {b : B} :
    Runs machine (chain one next) s (.ok b) u ↔
    ∃ a t, Runs machine one s (.ok a) t ∧ Runs machine (next a) t (.ok b) u := by
  rw [chain,Runs.bind_iff]
  constructor
  · rintro ⟨a,t,first,rest⟩
    cases a with
    | ok v => exact ⟨v,t,first,rest⟩
    | abrupt => cases (Runs.done_iff.mp rest).1
  · rintro ⟨a,t,first,rest⟩
    exact ⟨_,_,first,rest⟩

def run (f : X → Code W (Result E A)) : List X → Code W (Result E (List A))
  | [] => .done (.ok [])
  | x::xs => chain (f x) fun a => chain (run f xs) fun rest => .done (.ok (a::rest))

def Implements (f : X → Code W (Result E A)) (act : Action W E X A) :=
  ∀ x s, effect (f x) s = act s x

variable {f : X → Code W (Result E A)} {act : Action W E X A} {xs : List X}
  {out : Result E (List A)}

theorem effect_eq (ok : Implements f act) (xs : List X) (s : W) :
    effect (run f xs) s = visit act s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [run,chain,sequence,ok,visit]
    apply ModuleLogic.transition rfl
    rintro ⟨result,w⟩
    cases result with
    | abrupt => rfl
    | ok a =>
      dsimp only
      rw [chain,sequence,ih]
      apply ModuleLogic.transition rfl
      rintro ⟨tail,z⟩
      cases tail <;> rfl

theorem ordered (ok : Implements f act) :
    Runs machine (run f xs) s out t ↔ Ordered act s xs (out,t) := by
  rw [Flow.Linear.runs_iff,effect_eq ok,visit_iff]

theorem skip_tail {x : X} {e : E} {vs : List A} (ok : Implements f act)
    (before : Runs machine (run f xs) s (.ok vs) t)
    (bad : Runs machine (f x) t (.abrupt e) u) (ys : List X) :
    Runs machine (run f (xs ++ x :: ys)) s (.abrupt e) u := by
  have failed := Flow.Linear.runs_iff.mp bad
  rw [ok] at failed
  exact (ordered ok).mpr (((ordered ok).mp before).append_failure failed ys)

end JsProof.JSCert.Registered.OrderedActions

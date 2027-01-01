import FlowGeneratorControlPlan
import Test262GeneratorControlRequest

/-! Interpret requests on the memory component. Assignment evaluates the
base once, validates the property before suspension, then writes to that
same object. A recursive request allocates a fresh TypeError. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorControlComposition
open GeneratorControl (V Host Events Receipt End Request Exit)
open Flow (Runs Visits)
open Flow.Linear (Code Projection effect)
open GeneratorControl (Memory Observation Send Target Accepted)
open Flow.Linear (fetch insist)

abbrev Operation := GeneratorControl.Op

def memory : Projection Memory GeneratorControl.State :=
  Flow.Linear.projection GeneratorControl.State.memory (fun s h => {s with memory := h})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def input (scope : GeneratorControl.Scope) : GeneratorControl.Expr → Code Memory V
  | .atom a => .read fun h => fetch (h.atom scope a) .done
  | .construct ctor => .read fun h =>
    insist (h.hasCtor ctor && (GeneratorControl.find scope ctor).isNone)
      (.action (fun s => some (s.error ctor)) "error object")

theorem input_eq (scope : GeneratorControl.Scope) (e : GeneratorControl.Expr) (h : Memory) :
    effect (input scope e) h = e.eval h scope := by
  cases e with
  | atom a =>
    rw [input,effect,Flow.Linear.lookup,GeneratorControl.Expr.eval]
    cases h.atom scope a <;> rfl
  | construct ctor =>
    rw [input,effect,Flow.Linear.test,GeneratorControl.Expr.eval]
    cases (h.hasCtor ctor && (GeneratorControl.find scope ctor).isNone)
    · rfl
    · rfl

def update (post : Option Memory) : Code Memory V :=
  fetch post fun h => .write h (.done .undef)

def operation : Operation → Code Memory V
  | .eval scope e => input scope e
  | .count scope name amount =>
    insist (GeneratorControl.find scope name).isNone (.read fun h =>
      fetch (h.lookup scope name) fun
        | .primitive (.number old) =>
          fetch (CallbackScripts.exactAdd old (.ofNat amount)) fun n =>
            .read fun t => update (t.set name (.primitive (.number n)))
        | _ => .blocked "counter")
  | .reference scope base key => .read fun h =>
    fetch (h.lookup scope base) fun
      | .object i => .read fun t => fetch (t.read i key) fun _ => .done (.object i)
      | _ => .blocked "assignment base"
  | .write (.object i) key v => .read fun t => update (t.write i key v)
  | .write _ _ _ => .blocked "write base"
  | .reenter scope target _ => .read fun h =>
    insist (h.sameGenerator scope target)
      (.action (fun t => some (t.error "TypeError")) "recursive call")

theorem update_eq (post : Option Memory) (h : Memory) :
    effect (update post) h = (do return (.undef,← post)) := by
  cases post <;> rfl

private theorem bind_some {A B : Type} (a : A) (f : A → Option B) :
    (some a >>= f) = f a := rfl

theorem fits : Fits GeneratorControl.host operation := by
  intro op h
  cases op with
  | eval => exact input_eq ..
  | count scope name amount =>
    rw [operation,Flow.Linear.test,GeneratorControl.host]
    cases (GeneratorControl.find scope name).isNone
    · rfl
    · rw [GeneratorControl.entrust rfl,bind_some,bind_some,effect,Flow.Linear.lookup]
      rcases h.lookup scope name with _|(_|_|_)
      · rfl
      · rename_i d
        cases d <;> try rfl
        rename_i old
        rw [bind_some,bind_some,Flow.Linear.lookup]
        dsimp only
        cases CallbackScripts.exactAdd old (.ofNat amount)
        · rfl
        · rw [bind_some,bind_some,effect,update_eq]
      · rfl
      · rfl
  | reference scope base key =>
    rw [operation,effect,Flow.Linear.lookup,GeneratorControl.host]
    rcases h.lookup scope base with _|(_|_|_) <;> try rfl
    rename_i i
    rw [bind_some,bind_some,effect,Flow.Linear.lookup]
    dsimp only
    cases h.read i key <;> rfl
  | write base key value =>
    cases base <;> try rfl
    exact update_eq _ _
  | reenter scope target _ =>
    rw [operation,effect,Flow.Linear.test,GeneratorControl.host]
    cases h.sameGenerator scope target
    · rfl
    · rfl

end JsProof.Test262.GeneratorControlComposition

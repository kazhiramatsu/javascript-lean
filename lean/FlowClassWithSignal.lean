import FlowClassWithCore

/-! Lift exact store transitions to normal completions. Only a matching
    exception reaches the handler, with its post-throw world and log. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

variable {A : Type}

def changed {f : World → Option World} (x : Code Unit)
    (ok : ∀ s, effect x s = (f s).map receipt) : Built (alter f) where
  code := x.bind fun _ => .done (.normal ())
  compiled s := by
    rw [sequence,ok]
    dsimp only [alter]
    cases f s <;> rfl

def computed {f : World → Option (A × World)} (x : Code A)
    (ok : ∀ s, effect x s = f s) : Built (action f) where
  code := x.bind fun a => .done (.normal a)
  compiled s := by
    rw [sequence,ok]
    dsimp only [action]
    cases f s <;> rfl

def handle (k : Kind) (act : Code (Signal Unit)) : Code (Signal Unit) :=
  act.bind fun
  | .normal _ => .blocked "expected abrupt completion"
  | .abrupt why => insist (decide (why.kind = k)) (record (.caught why)).code

def catchAt (k : Kind) {e : Eval Unit} (p : Built e) : Built (catches k e) where
  code := handle k p.code
  compiled s := by
    rw [handle,sequence,p.compiled]
    dsimp only [catches]
    cases e.run s with
    | none => rfl
    | some out =>
      obtain ⟨status,t⟩ := out
      cases status with
      | normal => rfl
      | abrupt why =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases decide (why.kind = k) <;> rfl

theorem blocking {k s t out} (why : String) :
    ¬ Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (handle k (.blocked why)) s)
      (Flow.VM.start (.done out) t) := by
  rw [Flow.Linear.trace_iff,handle,sequence,effect]
  intro h
  cases h

def assign (x : String) (v : V) : Code Unit :=
  .read fun s => fetch (ProxyCall.change s.vars x v) fun vars => .write {s with vars} (.done ())

theorem assign_effect (x v s) : effect (assign x v) s = (s.assign x v).map receipt := by
  rw [assign,effect,World.assign]
  apply Flow.Linear.Gate.found
  intro vars
  rfl

def assignment (x : String) (v : V) : Built (alter fun s => s.assign x v) :=
  changed (assign x v) (assign_effect x v)

def fresh (o : Object) : Code ObjectId := emit fun s => s.fresh o

theorem fresh_effect (o s) : effect (fresh o) s = some (s.fresh o) := rfl

end JsProof.Test262.ProxyWith.ScopeFlow

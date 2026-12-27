import Test262AsyncEvalDefaultSlots

/-!
Activation and the source observer. Calls to ordinary async functions reject an already allocated capability. Other calls propagate an instantiation error synchronously, including calls to async generators.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncEvalDefault
open AsyncEvalParams (Constructor)
open Values (Datum Text)

structure Program where
  fn : Callable
  expected : Constructor
  count : Nat
  deriving Lean.ToExpr

def valid (f : Callable) : Bool :=
  f.names.all admissible && Defaults.Read.unique f.names &&
    !(f.generator && decide (f.form = .arrow))

inductive Exit where
  | thrown | returned | suspended
  | promise (rejected : Bool)
  deriving DecidableEq

structure Effect where
  counter : Nat
  assigned : Option (String × Datum)
  bodyStarted : Bool
  iteratorCreated : Bool
  exit : Exit

def early (f : Callable) (old : Nat) : Effect :=
  ⟨old,none,false,false,if f.promise then .promise true else .thrown⟩

def continueCall (f : Callable) (old : Nat) (d : Declaration) : Effect :=
  let assignment := some (d.name,d.initial.getD .undef)
  if f.generator then ⟨old,assignment,false,true,.suspended⟩
  else ⟨old+1,assignment,true,false,if f.promise then .promise false else .returned⟩

/-- The counter records the number of body entries, starting at zero in
each source. If instantiation fails neither the nested var initializer
nor the body runs. -/
def invoke (f : Callable) (old : Nat) (d : Declaration) : Effect :=
  if place f d.name = .syntaxError then early f old else continueCall f old d

theorem early_iff (f : Callable) (old : Nat) (d : Declaration) (ok : d.name ≠ "arguments") :
    (invoke f old d).assigned = none ↔ d.name ∈ f.names := by
  rw [← error_iff f ok,invoke]
  split
  · rename_i hit
    exact ⟨fun _ => hit,fun _ => rfl⟩
  · rename_i miss
    refine ⟨?_,fun h => False.elim (miss h)⟩
    unfold continueCall
    split <;> intro h <;> cases h

theorem skip_initializer (f : Callable) (old : Nat) (name : String)
    (ok : name ≠ "arguments") (bound : name ∈ f.names) (rhs : Option Datum) :
    invoke f old ⟨name,rhs⟩ = early f old := by
  unfold invoke
  exact ite_eq_left ((error_iff f ok).mpr bound)

theorem fresh_call (f : Callable) (old : Nat) (d : Declaration)
    (ok : d.name ≠ "arguments") (fresh : d.name ∉ f.names) :
    invoke f old d = continueCall f old d := by
  rw [invoke,ite_eq_right (fun h => fresh ((error_iff f ok).mp h))]

theorem generator_no_iterator (f : Callable) (old : Nat)
    (g : f.generator = true) (ok : f.current ≠ "arguments") (v : Option Datum) :
    invoke f old ⟨f.current,v⟩ = ⟨old,none,false,false,.thrown⟩ := by
  rw [skip_initializer f old _ ok (List.mem_append_right _ (.head _)),early,immediate_generator f g]
  rfl

structure Client where
  promise : Bool
  syntaxFailure : Bool
  constructorOK : Bool
  countOK : Bool

def client (p : Program) (d : Declaration) : Client :=
  let result := invoke p.fn 0 d
  let syntaxFailure := match result.exit with
    | .thrown | .promise true => true
    | _ => false
  ⟨p.fn.promise,syntaxFailure,decide (p.expected = Constructor.syntax),
    decide (result.counter = p.count)⟩

def Client.Correct (c : Client) : Prop :=
  c.syntaxFailure = true ∧ c.constructorOK = true ∧ c.countOK = true

theorem correct_iff (p : Program) (d : Declaration) (ok : d.name ≠ "arguments") :
    (client p d).Correct ↔ d.name ∈ p.fn.names ∧ p.expected = Constructor.syntax ∧ p.count = 0 := by
  rw [← error_iff p.fn ok,client,invoke]
  split
  · rename_i hit
    unfold Client.Correct early
    cases p.fn.promise <;> simp only [decide_eq_true_iff] <;>
      exact ⟨fun h => ⟨hit,h.2.1,h.2.2.symm⟩,fun h => ⟨rfl,h.2.1,h.2.2.symm⟩⟩
  · rename_i miss
    refine ⟨?_,fun h => False.elim (miss h.1)⟩
    unfold Client.Correct continueCall
    split <;> cases p.fn.promise <;> intro h <;> have bad := h.1 <;> cases bad

end JsProof.Test262.AsyncEvalDefault

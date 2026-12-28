import Test262AsyncFromSyncSyntax

/-!
BindingIdentifier : await is barred by the Module goal or the +Await grammar parameter. The static block starts with +Await and its class is strict in either Script mode. Ordinary arrow FunctionBody resets the parameter. An asynchronous arrow does not.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StaticArrow
inductive Binding where
  | className
  | lexicalConst
  | functionName
  | lexicalLet
  | catchParameter
  | usingName
  | varName
  | varArray
  | varObject
  deriving Lean.ToExpr, DecidableEq

inductive Goal where
  | script | module
  deriving DecidableEq

inductive Zone where
  | directly
  | ordinary
  | asynchronous
  deriving Lean.ToExpr, DecidableEq

def Zone.awaitParam : Zone → Bool
  | .directly | .asynchronous => true
  | .ordinary => false

-- Contains does not descend into a FunctionDeclaration. It ignores
-- arrows too for the particular syntax-directed query "await".
def containsAwait : Zone → Binding → Bool
  | .directly,.functionName => false
  | .directly,_ => true
  | _,_ => false

def identifier (goal : Goal) (zone : Zone) :=
  decide (goal = .script) && !zone.awaitParam

def legal (goal : Goal) (zone : Zone) (b : Binding) :=
  identifier goal zone && !containsAwait zone b

theorem legal_iff {goal zone b} :
    legal goal zone b = true ↔ goal = .script ∧ zone = .ordinary := by
  constructor
  · intro ok
    rw [legal,Bool.and_eq_true,identifier,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨ok.1.1,?_⟩
    cases zone <;> first | rfl | cases ok.1.2
  · rintro ⟨rfl,rfl⟩
    rfl

theorem direct_invalid (b) : legal .script .directly b = false := rfl
theorem module_invalid (z b) : legal .module z b = false := rfl
theorem async_invalid (b) : legal .script .asynchronous b = false := rfl

def Binding.draftOnly : Binding → Bool
  | .usingName => true
  | _ => false

structure Program where
  zone : Zone
  binding : Binding
  deriving Lean.ToExpr

def belongs (draft : Bool) (p : Program) := decide (p.binding.draftOnly = draft)

theorem disjoint {p} (h : belongs false p = true) : belongs true p = false := by
  have eq : p.binding.draftOnly = false := of_decide_eq_true h
  rw [belongs,eq]
  rfl

end JsProof.Test262.StaticArrow

import Test262WhiteScriptExec

/-!
One operational certificate for each admitted program. The enabled flag
separates ordinary Scripts from the hosts permitting direct eval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhiteScript
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token lex string take different fromText)


inductive Program where
  | assign (n expected : Nat)
  | empty (first second : Text) (n expected : Nat)
  | compare (dynamic : Bool) (pairs : List Pair)
  | invalid (body : Text)
  deriving Repr, Lean.ToExpr

def approved (enabled : Bool) : Program → Bool
  | .assign n expected => decide (enabled = false ∧ n = expected)
  | .empty a b n expected =>
    decide (enabled = true ∧ n = expected ∧ fromText a = some [] ∧ fromText b = some [])
  | .compare dynamic ps =>
    decide (enabled = dynamic ∧ ps.isEmpty = false) && ps.all (Pair.agrees dynamic)
  | .invalid text => enabled && invalidName text

/-- Both an empty eval before initialization and one after initialization
return undefined. Neither touches the caller's binding or creates another. -/
inductive EmptyEval (strict : Bool) (text : Text) (env : TopLevel.Env) :
    Objects.Value → TopLevel.Env → Prop where
  | empty : EmptyBody text → EmptyEval strict text env .undef env

def Observed (enabled : Bool) (p : Program) : Prop :=
  match p with
  | .assign n expected => enabled = false ∧ n = expected ∧ FreshRun expected
  | .empty a b n expected =>
    enabled = true ∧ n = expected ∧ fromText a = some [] ∧ fromText b = some [] ∧
      FreshRun expected ∧ ∀ strict env, EmptyEval strict a env .undef env ∧
        EmptyEval strict b env .undef env
  | .compare dynamic ps => enabled = dynamic ∧ ps.isEmpty = false ∧
      ps.all (Pair.agrees dynamic) = true ∧ ∀ p ∈ ps, Pair.Checked dynamic p
  | .invalid text => enabled = true ∧ invalidName text = true ∧ Invalid text

theorem approved_iff : approved enabled p = true ↔ Observed enabled p := by
  cases p with
  | assign =>
    rw [approved,decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1,h.2,setX _⟩,fun h => ⟨h.1,h.2.1⟩⟩
  | empty =>
    rw [approved,decide_eq_true_eq]
    constructor
    · rintro ⟨ok,eq,a,b⟩
      exact ⟨ok,eq,a,b,setX _,fun _ _ => ⟨.empty (WhiteLex.nested a).2,
        .empty (WhiteLex.nested b).2⟩⟩
    · rintro ⟨ok,eq,a,b,_⟩
      exact ⟨ok,eq,a,b⟩
  | compare =>
    rw [approved,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨ok,ne⟩,passed⟩
      exact ⟨ok,ne,passed,checked_all passed⟩
    · rintro ⟨ok,ne,passed,_⟩
      exact ⟨⟨ok,ne⟩,passed⟩
  | invalid =>
    rw [approved,Bool.and_eq_true]
    exact ⟨fun h => ⟨h.1,h.2,lexical_error h.2⟩,fun h => ⟨h.1,h.2.1⟩⟩

end JsProof.Test262.WhiteScript

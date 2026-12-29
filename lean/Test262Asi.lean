import Test262AsiEval

/-!
A successful replay binds the strict or ordinary source to one scanner
derivation, consumes the entire token stream and exhibits a normal run.
The fragment has no implicit global creation and no strict-only names.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

def check (p : Stmt) : Bool :=
  match evaluate 16 p (initial p) with
  | some (out,_) => decide (out.exit = .normal)
  | none => false

def Verified (p : Stmt) :=
  (∀ name, name ∈ p.names → get name (initial p) = some .undef) ∧
  ∃ result store, Runs p (initial p) result store ∧ result.exit = .normal

theorem verified {p : Stmt} (ok : check p = true) : Verified p := by
  refine ⟨fun _ bound => hoisted bound,?_⟩
  unfold check at ok
  cases run : evaluate 16 p (initial p) with
  | none => rw [run] at ok; cases ok
  | some pair =>
    obtain ⟨out,t⟩ := pair
    rw [run] at ok
    exact ⟨out,t,sound run,of_decide_eq_true ok⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ header body ts p, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Scan.Scanned false (bytes body) ts ∧
    parse ts = some p ∧ Verified p

theorem pass {raw header body ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨header,body,ts,p,congrArg (script strict) bind,comment,scanned lex,parsed,verified ok⟩

end JsProof.Test262.Asi

import Test262Asi

/-!
The observer and replay share one expectation. All top-level var
bindings must be present, and no undeclared name may be reported.
A Spec completion can be empty, unlike a Script's reported value.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

/-- A missing completion after the Script body leaves the directive's
    value in strict mode. A present undefined supersedes that value. -/
def scriptValue (strict : Bool) (v : Option Datum) :=
  v.getD (if strict then .text ((bytes "use strict").map Char.toNat) else .undef)

theorem directive : scriptValue true none = .text [117,115,101,32,115,116,114,105,99,116] := rfl

theorem undefined_overrides (strict : Bool) : scriptValue strict (some .undef) = .undef := rfl

structure Report where
  completion : Option Datum
  bindings : List (String × Datum)

def covers (p : Stmt) (r : Report) :=
  p.names.all (fun x => r.bindings.any (fun kv => kv.1 == x)) &&
  r.bindings.all (fun kv => p.names.contains kv.1)

def matchesReport (r : Report) (p : Stmt) : Bool :=
  match evaluate 16 p (initial p) with
  | none => false
  | some (c,t) => decide (c.exit = .normal ∧ c.value = r.completion) &&
      covers p r && r.bindings.all fun kv => decide (get kv.1 t = some kv.2)

def Agrees (strict : Bool) (p : Stmt) (r : Report) :=
  covers p r = true ∧
  ∃ c t, Runs p (initial p) c t ∧ c.exit = .normal ∧ c.value = r.completion ∧
    scriptValue strict c.value = scriptValue strict r.completion ∧
    ∀ pair, pair ∈ r.bindings → get pair.1 t = some pair.2

private theorem at_member {xs : List α} {p : α → Bool} {x : α}
    (ok : xs.all p = true) (mem : x ∈ xs) : p x = true := by
  induction mem with
  | head =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact ok.1
  | tail _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact ih ok.2

theorem agrees {r p} (ok : matchesReport r p = true) (strict : Bool) : Agrees strict p r := by
  unfold matchesReport at ok
  cases run : evaluate 16 p (initial p) with
  | none => rw [run] at ok; cases ok
  | some pair =>
    obtain ⟨c,t⟩ := pair
    rw [run] at ok
    dsimp only at ok
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨exit,same⟩,cover⟩,values⟩ := ok
    refine ⟨cover,c,t,sound run,exit,same,congrArg (scriptValue strict) same,?_⟩
    intro key member
    have one := at_member values member
    exact of_decide_eq_true one

def Reported (r : Report) (strict : Bool) (effective : String) :=
  ∃ header body ts p, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Scan.Scanned false (bytes body) ts ∧
    parse ts = some p ∧ Agrees strict p r

theorem reports {raw header body ts p r}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : matchesReport r p = true) (strict : Bool) : Reported r strict (script strict raw) :=
  ⟨header,body,ts,p,congrArg (script strict) bind,comment,scanned lex,parsed,agrees ok strict⟩

end JsProof.Test262.Asi

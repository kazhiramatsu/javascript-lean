import Test262ForOfScopeRead

/-!
Three distinct source profiles. Every admitted call of eval occurs
in the sloppy script whose reader fixes a single var declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Lexical
def allowed (mode : Mode) (strict : Bool) : Bool := !strict || decide (mode = .both)

def Pass (mode : Mode) (strict : Bool) (source : String) : Prop :=
  allowed mode strict = true ∧ ∃ ts p, LexedWith lexAll strict source ts ∧
    read mode ts = some p ∧ Observed p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) := by
  refine ⟨?_,ts,p,lexedWith lexAll bind comment tokens strict,parsed,check_iff.mp ok⟩
  cases strict <;> rfl

theorem pass_sloppy {mode} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : read mode ts = some p)
    (ok : check p = true) : Pass mode false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lexAll bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {mode strict source} (ok : Pass mode strict source) :
    (strict = true → mode = .both) ∧
      ∃ ts p, LexedWith lexAll strict source ts ∧ read mode ts = some p ∧ check p = true := by
  obtain ⟨permitted,ts,p,lexed,parsed,observed⟩ := ok
  refine ⟨?_,ts,p,lexed,parsed,check_iff.mpr observed⟩
  intro h
  subst strict
  exact of_decide_eq_true permitted

theorem no_strict_eval (source) : ¬Pass .eval true source := by
  intro bad
  have impossible := (replay bad).1 rfl
  cases impossible

end JsProof.Test262.ForOf.Lexical

import Test262ClassicForDeepRead

/-!
The complete Script determines the declaration mode, the early
self-assignments, the nine-level execution and the entire checked
result. The implied-global form has no strict-mode certificate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForDeep
open ClassicForLabel (lex)

def Pass (mode : Mode) (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lex strict source ts ∧ read mode ts = some p ∧
    BoundNames p.layout strict ∧ Printed p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) := by
  refine ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,bindings ?_,check_iff.mp ok⟩
  rw [Layout.permitted,read_mode parsed]
  cases strict <;> rfl

theorem pass_sloppy {mode} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read mode ts = some p)
    (ok : check p = true) : Pass mode false (script false raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens false,parsed,bindings rfl,check_iff.mp ok⟩

theorem replay {mode strict source} (ok : Pass mode strict source) :
    (strict = true → mode = .both) ∧
      ∃ ts p, LexedWith lex strict source ts ∧ read mode ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lexed,parsed,bound,observed⟩ := ok
  refine ⟨?_,ts,p,lexed,parsed,check_iff.mpr observed⟩
  intro h
  subst strict
  have closed : p.layout.mode = .both := of_decide_eq_true bound.allowed
  exact (read_mode parsed).symm.trans closed

theorem no_strict_implicit (source) : ¬Pass .sloppy true source := by
  intro bad
  cases (replay bad).1 rfl

end JsProof.Test262.ClassicForDeep

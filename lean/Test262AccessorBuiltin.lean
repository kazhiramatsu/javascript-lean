import Test262AccessorBuiltinRead

/-!
No assignments or user code occur along the successful paths. Both script modes evaluate each probe in order. For a caught failed lookup the realm allocates the actual exception after the abstract TypeError result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorBuiltin
def check (p : Program) := (run p).isSome

theorem check_iff : check p = true ↔ ∃ h, Runs p h := by
  constructor
  · intro ok
    cases result : run p with
    | none => rw [check,result] at ok; cases ok
    | some h => exact ⟨h,run_iff.mp result⟩
  · rintro ⟨h,ran⟩
    rw [check,run_iff.mpr ran]
    rfl

def Pass (strict : Bool) (src : String) :=
  ∃ ts p h, LexedWith lex strict src ts ∧ Read.script ts = some (p,[]) ∧ Runs p h

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨h,ran⟩ := check_iff.mp ok
  exact ⟨ts,p,h,lexedWith lex bind comment tokens strict,parse_iff.mp parsed,ran⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,h,tokens,parsed,ran⟩ := ok
  exact ⟨ts,p,tokens,parse_iff.mpr parsed,check_iff.mpr ⟨h,ran⟩⟩

end JsProof.Test262.AccessorBuiltin

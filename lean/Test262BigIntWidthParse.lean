import Test262BigIntWidthScope

/-! A whole Script must invoke a width intrinsic and observe at
least one return, throw or counter assertion. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntWidth

abbrev lexAll := DataViewNumericScan.lexAll

def uses : Statement → Bool
  | .invoke .. => true
  | _ => false

def checks : Statement → Bool
  | .invoke _ (.exactValue _) | .count _ => true
  | _ => false

def parse (ts : Lex.Tokens) : Option Program := do
  let rows ← Parser.script ts.length {} (ts.map Lex.Token.kind)
  guard (rows.any uses && rows.any checks)
  return rows

theorem observed (ok : parse ts = some p) : p.any uses = true ∧ p.any checks = true := by
  obtain ⟨_,_,rest⟩ := Objects.Assign.bind_some_iff.mp ok
  rw [guard] at rest
  split at rest
  next checked => cases rest;rw [Bool.and_eq_true] at checked;exact checked
  next => cases rest

end JsProof.Test262.BigIntWidth

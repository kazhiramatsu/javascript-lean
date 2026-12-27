import Test262ArraySearchSyntax

/-! A proposal shared by descriptor and array-search proofs. The cases
check each of its fields by reduction before applying a semantic rule. -/
open JsProof.Test262 JsProof.Values

deriving instance Lean.ToExpr for JsProof.Test262.Lex.Slot

-- Each proposed intermediate string and token stream has its own
-- kernel equality, including comment erasure and arrow rewriting.
structure SearchTrace (α : Type) where
  normalized : String
  masked : String × List Lex.Slot
  stripped : String
  rewritten : String
  plain : JsProof.Values.Source.Tokens
  tokens : Lex.Tokens
  statements : List α
  deriving Lean.ToExpr

def proposeSearch {α : Type} (source : String) (parse : Lex.Tokens → Option (List α)) :
    Option (SearchTrace α) := do
  let .ok masked := Lex.prepare source | none
  let stripped ← Assignments.stripComments masked.1
  let rewritten ← Arrow.prepare stripped
  let .ok raw := Assignments.lexAll masked.1 | none
  let .ok ts := Lex.restore masked.2 raw | none
  let ss ← parse ts
  return ⟨source, masked, stripped, rewritten, raw, ts, ss⟩

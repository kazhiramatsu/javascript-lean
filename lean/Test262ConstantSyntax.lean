import Test262Globals

/-! A single verifyProperty call with either the literal-only descriptor
or a leading value field holding a closed reference expression. All
remaining fields go through the same duplicate and end-of-input checks. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Constants
open Values

inductive Reference where
  | binding (name : String)
  | prototype (name : String)
  | ofNew (name : String)
  deriving Repr, Lean.ToExpr

structure Statement where
  base : Properties.Statement
  expression : Option Reference
  deriving Repr, Lean.ToExpr

private def expression : Source.Tokens → Option (Reference × Source.Tokens)
  | ⟨.word "Object",_,_⟩ :: ⟨.dot,_,_⟩ :: ⟨.word "getPrototypeOf",_,_⟩ :: ⟨.lp,_,_⟩ ::
    ⟨.word "new",_,_⟩ :: ⟨.word name,_,_⟩ :: ⟨.lp,_,_⟩ :: ⟨.rp,_,_⟩ :: ⟨.rp,_,_⟩ ::
    ⟨.comma,_,_⟩ :: rest => some (.ofNew name,rest)
  | ⟨.word name,_,_⟩ :: ⟨.dot,_,_⟩ :: ⟨.word "prototype",_,_⟩ :: ⟨.comma,_,_⟩ ::
    rest => some (.prototype name,rest)
  | ⟨.word name,_,_⟩ :: ⟨.comma,_,_⟩ :: rest => some (.binding name,rest)
  | _ => none

private def referenced (ts : Source.Tokens) : Option Statement := do
  let front := ts.take 7
  let [.word "verifyProperty",.lp,.word _,.comma,.text _,.comma,.lc] :=
      front.map Source.Token.kind | none
  let ⟨.word "value",_,_⟩ :: ⟨.colon,_,_⟩ :: tail := ts.drop 7 | none
  let (ref,rest) ← expression tail
  let [base] ← Properties.parse (front ++ rest) | none
  guard base.value.isNone
  return ⟨base,some ref⟩

def parse (ts : Source.Tokens) : Option (List Statement) :=
  match Properties.parse ts with
  | some [base] => some [⟨base,none⟩]
  | _ => (referenced ts).map (fun s => [s])

end JsProof.Test262.Constants

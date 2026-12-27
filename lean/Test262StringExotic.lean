import Test262StringExoticRead

/-! Source-bound Script proofs for string property reads. No prototype
patching is admitted. The sole implementation-dependent arithmetic
case records the exact-at-operands condition in Resolves. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringExotic

def operands (p : Program) : List (Nat × Nat) :=
  p.tests.filterMap fun
    | .same (.powerMinus x n _) _ => some (x,n)
    | _ => none

def Pass (helpers : Bool) (powers : List (Nat × Nat)) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ operands p = powers ∧ Verified helpers p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {p : Program} {helpers : Bool} {powers : List (Nat × Nat)}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewNumericScan.lexCut a b body = .ok ts) (parsed : parse ts = some p)
    (uses : operands p = powers)
    (ok : check helpers p = true) (strict : Bool) : Pass helpers powers strict (script strict src) :=
  ⟨a,b,ts,p,lexedWith _ bind comment tokens strict,parsed,uses,verified ok⟩

end JsProof.Test262.StringExotic

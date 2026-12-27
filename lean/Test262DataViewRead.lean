import Test262DataViewTable

/-! A complete closed Script of DataView method or descriptor extraction,
fresh values and assert.throws with a single explicit this argument.
Arrow.lexAll keeps arrow adjacency and never accepts postfix ++ as =>. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.DataViewBrand
open Objects DataViews TypedArrayBrands

abbrev lexAll := Arrow.lexAll

inductive Target where
  | method (op : Operation)
  | getter (g : DataViews.Getter)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | bind (name : String) (init : Atom)
  | test (expected : DataViews.Error) (receiver : Atom)
  deriving Repr, Lean.ToExpr

structure Program where
  target : Target
  statements : List Statement
  deriving Repr, Lean.ToExpr

namespace Parser

def target : Atom → Option Target
  | .ref ⟨⟨"DataView",true⟩,some (.named key)⟩ => do
    return .method (← DataViewTable.lookup key)
  | .descriptor ⟨"DataView",true⟩ key true => do
    return .getter (← DataViewTable.accessor key)
  | _ => none

-- No harness alias for the abstract TypedArray exists in this profile.
-- Local references have no further property access.
def allowed (fn : String) : Atom → Bool
  | .ref ⟨⟨name,false⟩,none⟩
  | .dataView (.named name) _ _ => bindingName name && name != fn
  | .descriptor .. | .ref _ | .concise => false
  | _ => true

def call (fn : String) : Reader Atom
  | .word name :: .dot :: .word "call" :: .lp :: xs => do
    guard (name = fn)
    let (a,.rp :: tail) ← TypedArrayBrands.Parser.atom xs | none
    guard (allowed fn a)
    return (a,tail)
  | _ => none

def callback (fn : String) : Reader Atom
  | .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (a,.semi :: .rc :: tail) ← call fn xs | none
    return (a,tail)
  | .lp :: .rp :: .question :: xs => call fn xs
  | _ => none

def statement (fn : String) : Reader Statement
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: .comma :: rest => do
    let expected ← match error with
      | "TypeError" => some DataViews.Error.typeError
      | "RangeError" => some DataViews.Error.rangeError
      | _ => none
    let (receiver,tail) ← callback fn rest
    return (.test expected receiver,← AccessorScripts.Parser.endAssertion tail)
  | xs => do
    let (.bind name init,tail) ← TypedArrayBrands.Parser.statement xs | none
    guard (name ≠ fn ∧ allowed fn init = true)
    return (.bind name init,tail)

def statements (fn : String) : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (step,tail) ← statement fn ts
    return step :: (← statements fn n tail)

def program (ts : Tokens) : Option Program := do
  let (.bind name init,rest) ← TypedArrayBrands.Parser.statement ts | none
  let fn ← target init
  let body ← statements name rest.length rest
  guard (body.any (fun step => match step with | .test .. => true | _ => false))
  return ⟨fn,body⟩

end Parser

def parse (ts : Arrow.Tokens) := Parser.program (ts.map fun t => Lex.fromKind t.kind)

end JsProof.Test262.DataViewBrand

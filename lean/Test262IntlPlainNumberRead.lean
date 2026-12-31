import Test262IntlPlainNumberLex

/-!
Bind declarations and uses, including which receiver supplies the
needle of indexOf. Reject missing assertions and trailing statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPlainNumber
open Values Objects


open PromiseMethod (take)
open Intl.Options (ascii)

def signs (ts : Tokens) : Option Program := do
  let (a,t) ← contrast "formatter" (← take (declare "formatter") ts)
  let (b,[]) ← contrast "formatter" t | none
  return .signs a b

def pctDecl := declare "numberFormatter" ++ newNF "percentFormatter" ++
  [.word "undefined",.comma,.lc,.word "style",.colon,.str (ascii "percent"),.rc,.rp,.semi]

def percent (ts : Tokens) : Option Program := do
  let (x,t) ← formattedBy "numberFormatter"
    (← take (pctDecl ++ [.word "var",.word "formattedTwenty",.eq]) ts)
  let (y,t) ← formattedBy "percentFormatter"
    (← take [.semi,.word "var",.word "formattedTwentyPercent",.eq] t)
  let (msg,t) ← message (← take ([.semi] ++ assertCall false ++
    [.word "formattedTwentyPercent",.dot,.word "indexOf",.lp,.word "formattedTwenty",
      .rp,.comma,.minus,.number 1]) t)
  let (z,[]) ← contrast "percentFormatter" t | none
  return .percent x y msg z

def pairs : Nat → Tokens → Option (List (Text × Text))
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let ⟨.str raw,_⟩::⟨.rp,_⟩::⟨.comma,_⟩::⟨.str expected,_⟩::t ←
      take (assertCall true ++ formatCall "nf") ts | none
    let tail ← pairs n (← take [.rp,.semi] t)
    return (raw,expected)::tail

def precise (ts : Tokens) : Option Program := do
  let t ← take (newNF "nf" ++
    [.str (ascii "en-US"),.comma,.lc,.word "maximumFractionDigits",.colon,.number 20,
      .rc,.rp,.semi]) ts
  let cases ← pairs 32 t
  guard (!cases.isEmpty)
  return .strings cases

def parse (ts : Tokens) := signs ts <|> percent ts <|> precise ts
end JsProof.Test262.IntlPlainNumber

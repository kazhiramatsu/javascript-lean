import Test262IntlRoundInputLex

/-!
Accept the helper's explicit Number argument, the shared options form and
spread from a dense pair. The callback binder and => have no intervening
line terminator. Other input callbacks and unconsumed syntax are rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRoundInput
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)
open Intl.Options (ascii)
open IntlDecimalRound.Read (start opening)

def makeInput : Words :=
  [.comma,.lc,.word "makeInput",.colon,.word "Number",.rc]

def sharedCall : Words :=
  [.word "testNumberFormat",.lp,.word "locales",.comma,.word "numberingSystems",
    .comma,.word "options",.comma]

def shared (ts : Tokens) : Option (List Group) := do
  let (first,t) ← rows (← take [.word "var",.word "testData",.eq,.lc] ts)
  let (opts,t) ← bag (← take [.semi,.word "var",.word "options",.eq,.lc] t)
  let (second,t) ← rows (← take ([.semi] ++ sharedCall ++ [.word "testData",.rp,.semi,
    .word "var",.word "roundsToZero",.eq,.lc]) t)
  let [] ← take ([.semi] ++ sharedCall ++ [.word "roundsToZero"] ++ makeInput ++ [.rp,.semi]) t | none
  return [⟨.own,opts,first⟩,⟨.number,opts,second⟩]

def inlineCall (t : Tokens) : Option (Group × Tokens) := do
  let (opts,t) ← bag (← take opening t)
  let (xs,t) ← rows (← take [.comma,.lc] t)
  if let some tail := take (makeInput ++ [.rp,.semi]) t then
    return (⟨.number,opts,xs⟩,tail)
  return (⟨.own,opts,xs⟩,← take [.rp,.semi] t)

def direct : Nat → List Group → Tokens → Option (List Group)
  | _,gs,[] => do
    guard (gs.any (fun g => decide (g.via = .number)))
    return gs.reverse
  | 0,_,_ => none
  | n+1,gs,t => do
    let (g,t) ← inlineCall t
    direct n (g::gs) t

def row (t : Tokens) : Option (Group × Tokens) := do
  let (opts,t) ← bag (← take [.lb,.lc] t)
  let ⟨.word raw,_⟩::t ← take [.comma,.lc] t | none
  let ⟨.str expected,_⟩::t ← take [.colon] t | none
  guard ((JsProof.bytes raw).head?.any JsProof.digit)
  return (⟨.spread,opts,[(ascii raw,expected)]⟩,← take [.rc,.rb,.comma] t)

def packed : Nat → List Group → Tokens → Option (List Group)
  | _,gs,⟨.rb,_⟩::t => do
    let ⟨.arrow,false⟩::t ← take [.semi,.word "nfTestMatrix",.dot,.word "forEach",.lp,.lp,
      .word "nfTestValues",.rp] t | none
    let [] ← take [.lc,.word "testNumberFormat",.lp,.word "locales",.comma,
      .word "numberingSystems",.comma,.word "...",.word "nfTestValues",.rp,.rc,.rp] t | none
    return gs.reverse
  | 0,_,_ => none
  | n+1,gs,t => do
    let (g,t) ← row t
    packed n (g::gs) t

def matrix (t : Tokens) : Option (List Group) := do
  packed 16 [] (← take [.word "var",.word "nfTestMatrix",.eq,.lb] t)

def parse (ts : Tokens) : Option Program := do
  let (order,t) ← start ts
  let gs ← shared t <|> matrix t <|> direct 16 [] t
  guard (!gs.isEmpty)
  return ⟨order,gs⟩

end JsProof.Test262.IntlRoundInput

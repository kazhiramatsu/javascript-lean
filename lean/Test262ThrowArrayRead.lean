import Test262ThrowArrayCheck
import Test262ClassicForLabelRead

/-!
Full-token reader for two initialized arrays, direct and concatenating operands, catch ranges and strict guard comparisons. Error messages are parsed as complete, restricted concatenations. The loop update and both throw productions reject intervening newlines.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowArray
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight textToken numberToken)
open JsProof.Values (Text)
open ForInGuard (ne)

abbrev lex := ClassicForLabel.lex
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def item (name : String) (i : Nat) : Reader Text := fun ts => do
  let (x,ts) ← textToken (← take [.word name,.lb,.number i,.rb,.eq] ts)
  pure (x,← take [.semi] ts)

def declared (name : String) : Reader Triple := fun ts => do
  let ts ← take [.word "var",.word name,.eq,.word "new",.word "Array",.lp,.rp,.semi] ts
  let (x,ts) ← item name 0 ts
  let (y,ts) ← item name 1 ts
  let (z,ts) ← item name 2 ts
  pure (⟨x,y,z⟩,ts)

def named : Reader Bool
  | ⟨.word "mycars",_⟩::ts => some (false,ts)
  | ⟨.word "mycars2",_⟩::ts => some (true,ts)
  | _ => none

def operand : Reader Arg := fun ts => do
  if let some (side,ts) := named ts then
    pure (.existing side,ts)
  else
    let ts ← take [.word "new",.word "Array",.lp] ts
    let (x,ts) ← textToken ts
    let (y,ts) ← textToken (← take [.comma] ts)
    let (z,ts) ← textToken (← take [.comma] ts)
    pure (.fresh ⟨x,y,z⟩,← take [.rp] ts)

def expression : Reader Expression := fun ts => do
  let ts ← tight (← take [.word "try",.lc,.word "throw"] ts)
  if let some us := take [.word "mycars",.dot,.word "concat",.lp] ts then
    let (arg,us) ← operand us
    pure (.concat arg,← take [.rp] us)
  else
    let (a,ts) ← operand ts
    pure (.direct a,ts)

def message (off : Nat) (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word "throw"] ts)
  let (_,ts) ← textToken (← take [.word "new",.word "Test262Error",.lp] ts)
  let group := [.plus,.word "i",Lexeme.plus]
  let (_,ts) ← textToken (← take group ts)
  let (_,ts) ← textToken (← take group ts)
  let ts ← if let some ts := take group ts then pure ts
    else take [.plus,.lp,.word "i",.minus,.number off,.rp,.plus] ts
  let (_,ts) ← textToken ts
  let (_,ts) ← textToken (← take group ts)
  take [.plus,.word "e",.lb,.word "i",.rb,.rp,.semi] ts

def window : Reader Window := fun ts => do
  let (start,ts) ← numberToken (← take [.word "for",.lp,.word "var",.word "i",.eq] ts)
  let (stop,ts) ← numberToken (← take [.semi,.word "i",.word "<"] ts)
  let ts ← tight (← take [.semi,.word "i"] ts)
  let ts ← take [.increment,.rp,.lc,.word "if",.lp,.word "e",.lb,.word "i",.rb,ne] ts
  let (side,ts) ← named ts
  let ts ← take [.lb,.word "i"] ts
  let (off,ts) ← if let some us := take [.minus] ts then numberToken us else pure (0,ts)
  let ts ← message off (← take [.rb,.rp] ts)
  pure (⟨start,stop,side,off⟩,← take [.rc] ts)

def moreWindows : Nat → Reader (List Window)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some tail := take [.rc] ts then pure ([],tail)
    else
      let (w,ts) ← window ts
      let (ws,ts) ← moreWindows n ts
      pure (w :: ws,ts)

def trial : Reader Trial := fun ts => do
  let (expr,ts) ← expression ts
  let ts ← take [.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc] ts
  let (w,ts) ← window ts
  let (ws,ts) ← moreWindows 4 ts
  pure (⟨expr,w,ws⟩,ts)

def moreTrials : Nat → Tokens → Option (List Trial)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (r,ts) ← trial ts
    pure (r :: (← moreTrials n ts))

def parse (ts : Tokens) : Option Program := do
  let (left,ts) ← declared "mycars" ts
  let (right,ts) ← declared "mycars2" ts
  let (first,ts) ← trial ts
  pure ⟨left,right,first,← moreTrials 7 ts⟩

end JsProof.Test262.ThrowArray

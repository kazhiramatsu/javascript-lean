import Test262ClassLabelsChecks

/-!
Distinguish static and instance invocation. Only label positions admit the arguments token, no line break is permitted after break and continue or before arrow and postfix ++.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassLabels
open JsProof.Objects
open JsProof.Values (Text Number)
open GeneratorMeta (V key flag num ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight numberToken textToken)

abbrev lex := ClassicForLabel.lex

inductive Program where
  | labels (phase : Phase) (limit : Nat) (value : Text) (expected : Tests)
  | order (items : List Order.Item) (queries : List Order.Answer)
  deriving Repr, Lean.ToExpr

def push (ts : Tokens) : Option (Text × Tokens) := do
  let ts ← take [.word "sequence",.dot,.word "push",.lp] ts
  let (literal,ts) ← textToken ts
  pure (literal,← take [.rp,.semi] ts)

def elements : Nat → Tokens → Option (List Order.Item × Tokens)
  | 0,_ => none
  | _+1,⟨.rc,_⟩::ts => some ([],ts)
  | fuel+1,ts => do
    let ts ← take [.word "static"] ts
    let field := take [.word "x",.eq] ts
    let ts ← if field.isSome then field else take [.lc] ts
    let (x,ts) ← push ts
    let ts ← if field.isSome then some ts else take [.rc] ts
    let (items,tail) ← elements fuel ts
    pure (⟨field.isSome,x⟩::items,tail)

def assertion := [Lexeme.word "assert",.dot,.word "sameValue",.lp]

def queries : Nat → Tokens → Option (List Order.Answer)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (i,ts) ← numberToken (← take (assertion ++ [.word "sequence",.lb]) ts)
    let (text,ts) ← textToken (← take [.rb,.comma] ts)
    let rest ← queries fuel (← take [.rp,.semi] ts)
    pure ((i,text)::rest)

def order (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "sequence",.eq,.lb,.rb,.semi,.word "class",.word "C",.lc] ts
  let (items,ts) ← elements ts.length ts
  let checks ← queries ts.length ts
  pure (.order items checks)

def labelName (use : Use) (ts : Tokens) : Option Tokens := do
  guard (!contains use label)
  take [.word label] ts

def jump (keyword : String) (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word keyword] ts)
  take [.semi,.rc] (← labelName .target ts)

def programBody (ts : Tokens) : Option (Nat × Text × Tokens) := do
  let ts ← take [.colon,.word "for",.lp,.semi,.semi,.rp,.lc,.word "breakCount",.addEq,
    .number 1,.semi] (← labelName .label ts)
  let ts ← jump "break" ts
  let ts ← take [.colon,.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,
    .word "i",.word "<"] (← labelName .label ts)
  let (limit,ts) ← numberToken ts
  let ts ← tight (← take [.semi,.word "i"] ts)
  let ts ← take [.increment,.rp,.lc,.word "continueCount",.addEq,.number 1,.semi] ts
  let ts ← jump "continue" ts
  let (value,ts) ← textToken (← take [.colon,.word "labelledStatement",.eq] (← labelName .label ts))
  pure (limit,value,← take [.semi,.rc] ts)

def message (ts : Tokens) : Option Tokens := do
  let (_,ts) ← textToken (← take [.comma] ts)
  take [.rp,.semi] ts

def numberTest (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (v,ts) ← numberToken (← take (assertion ++ [.word name,.comma]) ts)
  pure (v,← message ts)

def labelled (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "breakCount",.eq,.number 0,.semi,
    .word "var",.word "continueCount",.eq,.number 0,.semi,
    .word "var",.word "labelledStatement",.semi,.word "class",.word "C",.lc] ts
  let block := take [.word "static",.lc] ts
  let ts ← if block.isSome then block else do
    let ts ← tight (← take [.word "x",.eq,.lp,.rp] ts)
    take [.arrow,.lc] ts
  let (limit,value,ts) ← programBody ts
  let ts ← if block.isSome then take [.rc] ts else
    take [.semi,.rc,.word "new",.word "C",.lp,.rp,.dot,.word "x",.lp,.rp,.semi] ts
  let (breaks,ts) ← numberTest "breakCount" ts
  let (resumes,ts) ← numberTest "continueCount" ts
  let (actual,ts) ← textToken (← take (assertion ++ [.word "labelledStatement",.comma]) ts)
  let [] ← message ts | none
  let phase := if block.isSome then Phase.staticBlock else .arrowField
  pure (.labels phase limit value ⟨breaks,resumes,actual⟩)

def parse (ts : Tokens) := order ts <|> labelled ts

end JsProof.Test262.ClassLabels

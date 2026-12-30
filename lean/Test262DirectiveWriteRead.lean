import Test262DirectiveWriteProgram
import Test262DirectiveRead

/-!
Recognize complete declaration, expression, nested and accessor programs.
A matching ReferenceError check encloses exactly the failing action.
The descriptor's parameter list and the later data assertions are explicit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DirectiveWrite
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take different)
open Directive (Body effective localMode key number)
open Directive (leading declaration textMessage continuation)

abbrev lex := WhiteLex.lex

def nullWrite : List Lexeme :=
  [.word "test262unresolvable",.eq,.word "null",.semi]

def same (part : List Lexeme) (ts : Tokens) : Option Tokens := do
  textMessage (← take ([.word "assert",.dot,.word "sameValue",.lp] ++ part) ts)

def nullAssert (ts : Tokens) := same [.word "test262unresolvable",.comma,.word "null"] ts

def trapped (ts : Tokens) :=
  take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,
    .word "function",.lp,.rp,.lc] ts

def closeTrap := take [.rc,.rp,.semi]

def funCall := take [.word "fun",.lp,.rp,.semi]

def directBody (parent : Body) (ts : Tokens) : Option (Program × Tokens) := do
  let (head,t) ← leading ts
  let (middle,t) ← leading (← take nullWrite t)
  let (catches,t) ← match nullAssert t with
    | some r => pure (false,r)
    | none => pure (true,t)
  let (tail,t) ← leading t
  return (⟨.direct,parent,head ++ (.other :: middle) ++ (.other :: tail),catches⟩,← take [.rc] t)

def named (parent : Body) (ts : Tokens) : Option (Program × Tokens) := do
  let (p,t) ← directBody parent (← declaration "fun" ts)
  if p.expectError then return (p,← closeTrap (← funCall (← trapped t)))
  return (p,← funCall t)

def literal (ts : Tokens) : Option (Program × Tokens) := do
  let (p,t) ← directBody [] (← take [.lp,.word "function",.lp,.rp,.lc] ts)
  guard (!p.expectError)
  return (p,← take [.rp,.lp,.rp,.semi] t)

def callback (parent : Body) (ts : Tokens) : Option (Program × Tokens) := do
  let (p,t) ← directBody parent (← trapped ts)
  guard p.expectError
  return (p,← take [.rp,.semi] t)

def nested (ts : Tokens) : Option (Program × Tokens) := do
  let (parent,t) ← leading (← declaration "testcase" ts)
  let (p,t) ← named parent t <|> callback parent t
  return (p,← take [.rc,.word "testcase",.lp,.rp,.semi] t)

def literalText (s : String) := Lexeme.str ((bytes s).map Char.toNat)

def beginObject := take [.word "var",.word "obj",.eq,.lc,.rc,.semi]

def openDescriptor := take [.word "Object",.dot,.word "defineProperty",.lp,.word "obj",
  .comma,literalText "accProperty",.comma,.lc]

def closeDescriptor := take [.rc,.rc,.rp,.semi]

def writeProperty := take [.word "obj",.dot,.word "accProperty",.eq,literalText "overrideData",.semi]

def dataWrite := take [.word "data",.eq,.word "value",.semi]

def dataCheck (s : String) := same [.word "data",.comma,literalText s]

def accessorHead (ts : Tokens) : Option (Action × Tokens) := do
  let ⟨.word op,_,_⟩::t := ts | none
  let t ← take [.colon,.word "function",.lp] t
  match op with
  | "get" => pure (.getter,← take [.rp,.lc] t)
  | "set" =>
    if let some u := take [.word "value",.rp,.lc] t then return (.setter,u)
    pure (.ignored,← take [.rp,.lc] t)
  | _ => none

def duplicateScript (ts : Tokens) : Option (Program × Tokens) := do
  let t ← openDescriptor (← take [.word "var",.word "data",.semi] (← beginObject ts))
  let (.setter,t) ← accessorHead t | none
  let (pre,t) ← leading t
  let t ← take [.word "var",.word "_10_1_1_28_s",.eq,.lc,.word "a",.colon,.number 1,.comma,
    .word "a",.colon,.number 2,.rc,.semi] t
  let (late,t) ← leading (← dataWrite t)
  let t ← dataCheck "overrideData" (← writeProperty (← closeDescriptor t))
  return (⟨.duplicate,[],pre ++ (.other :: late),false⟩,t)

def getOrSet (parent : Body) (error : Bool) (ts : Tokens) : Option (Program × Tokens) := do
  let (act,t) ← accessorHead (← openDescriptor (← beginObject ts))
  let (head,t) ← leading t
  let (late,t) ← leading (← take nullWrite t)
  let t ← if act = .setter then dataWrite t else do
    take [.number 11,.semi] (← continuation (← take [.word "return"] t))
  let t ← closeDescriptor t
  let t ← match act,error with
    | .getter,false => do
      nullAssert (← same [.word "obj",.dot,.word "accProperty",.comma,.number 11] t)
    | .getter,true =>
      take [.word "var",.word "temp",.eq,.word "obj",.dot,.word "accProperty",.same,.number 11,.semi] t
    | .setter,true | .ignored,true => writeProperty t
    | _,_ => none
  return (⟨act,parent,head ++ (.other :: late),error⟩,t)

def trappedAccessor (ts : Tokens) : Option (Program × Tokens) := do
  let (save,t) ← match take [.word "var",.word "data",.eq,literalText "data",.semi] ts with
    | none => pure (false,ts)
    | some r => pure (true,r)
  let (parent,t) ← leading (← trapped t)
  let (p,t) ← getOrSet parent true t
  guard ((p.action = .setter) ↔ save = true)
  let t ← closeTrap t
  if save then return (p,← dataCheck "data" t)
  return (p,t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← named [] ts <|> literal ts <|> callback [] ts <|> nested ts <|>
    duplicateScript ts <|> getOrSet [] false ts <|> trappedAccessor ts | none
  return p

end JsProof.Test262.DirectiveWrite

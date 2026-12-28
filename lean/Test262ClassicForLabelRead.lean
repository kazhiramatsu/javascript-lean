import Test262ClassicForLabelProgram
import Test262ForInGuardLex

/-!
Read the declaration in the loop head or the enclosing var list.
Only a real line terminator licenses insertion at the reset. Postfix
increment and named break/continue have restricted productions. The
adjacent comparison operators are single tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForLabel
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight textToken)
open ForOf (smallNumber)
open ForInGuard (ne testError)

open JsProof.Test262.Runtime.Lex (Part)

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '<','<'::_ | '<','!'::_ | '>','>'::_ => none
  | '<','='::xs => some (.symbol (.word "<="),xs)
  | '>','='::xs => some (.symbol (.word ">="),xs)
  | '<',xs => some (.symbol (.word "<"),xs)
  | '>',xs => some (.symbol (.word ">"),xs)
  | '=','='::'='::xs => some (.symbol .same,xs)
  | '=','='::xs => some (.symbol (.word "=="),xs)
  | c,xs => ForInGuard.piece line c xs

def tokenize : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (part,tail) ← piece line c cs
    let rest ← tokenize n part.after tail
    pure (part.emit line rest)

def lex (source : String) : JsProof.Result Tokens :=
  let cs := bytes source
  match tokenize (cs.length+1) false cs with
  | some tokens => .ok tokens
  | none => JsProof.reject "classicForLabel" "unsupported control-flow token"

def reset (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "__str",.eq,.str []] ts
  match take [.semi] ts with
  | some more => some more
  | none => do
    let next :: _ := ts | none
    guard next.line
    pure ts

def head (inlineVar : Bool) (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "for",.lp] ts
  let ts ← if inlineVar then take [.word "var"] ts else some ts
  take [.word name,.eq,.number 0,.semi,.word name] ts

def outerHead (inlineVar : Bool) (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "<"] (← head inlineVar "index" ts)
  let (limit,ts) ← smallNumber ts
  guard (0 < limit ∧ limit ≤ 10)
  pure (limit,← take [.semi,.word "index",.addEq,.number 1,.rp,.lc] ts)

def innerHead (inlineVar : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← head inlineVar "index_n" (← take [.word "nested",.colon] ts)
  let ts ← take [.word "<=",.word "index",.semi,.word "index_n"] ts
  take [.increment,.rp,.lc] (← tight ts)

def transfer (pair : Bool) (ts : Tokens) : Option (Transfer × Nat × Tokens) := do
  let ts ← take [.word "if",.lp,.word "index"] ts
  let ts ← if pair then take [.star,.word "index_n"] ts else some ts
  let ⟨.word op,_⟩ :: ts := ts | none
  let (cut,ts) ← smallNumber ts
  if op = (if pair then "==" else "<") then
    pure (.resume,cut,← take [.rp,.word "continue"] ts)
  else
    guard (op = (if pair then ">=" else ">"))
    pure (.stop,cut,← take [.rp,.word "break"] ts)

/-- Only an explicit label must occur before a line terminator. -/
def target (t : Target) (ts : Tokens) : Option Tokens := do
  let ts ← match t.name with
    | none => some ts
    | some name => do take [.word name] (← tight ts)
  take [.semi] ts

def post (ts : Tokens) : Option (Values.Text × Tokens) := do
  let ts ← take [.word "if",.lp,.word "__str",ne] ts
  let (written,ts) ← textToken ts
  let ts ← take [.rp,.lc] ts
  let ts ← testError [.plus,.word "__str"] ts
  pure (written,← take [.rc] ts)

def one (inlineVar : Bool) (ts : Tokens) : Option Job := do
  let (limit,ts) ← outerHead inlineVar (← reset ts)
  let (how,cut,ts) ← transfer false ts
  let ts ← take [.semi,.word "__str",.addEq,.word "index",.semi,.rc] ts
  let (written,[]) ← post ts | none
  pure ⟨how,cut,limit,.single,written⟩

def two (inlineVar : Bool) (t : Target) (ts : Tokens) : Option (Job × Tokens) := do
  let ts ← take [.word "outer",.colon] (← reset ts)
  let (limit,ts) ← outerHead inlineVar ts
  let ts ← innerHead inlineVar ts
  let (how,cut,ts) ← transfer true ts
  let ts ← target t ts
  let ts ← take [.word "__str",.addEq,.str [],.plus,.word "index",.plus,
    .word "index_n",.semi,.rc,.rc] ts
  let (written,ts) ← post ts
  pure (⟨how,cut,limit,.pairs t,written⟩,ts)

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "__str"] ts
  let pre := take [.comma,.word "index"] ts
  let outerOnly := pre.getD ts
  let headVar := pre.isNone
  match take [.semi] outerOnly >>= one headVar with
  | some j => pure ⟨headVar,j,[]⟩
  | none =>
    let ts ← if headVar then some ts else take [.comma,.word "index_n"] outerOnly
    let (a,ts) ← two headVar .nested (← take [.semi] ts)
    let (b,ts) ← two headVar .outer ts
    let (c,[]) ← two headVar .nearest ts | none
    pure ⟨headVar,a,[b,c]⟩

end JsProof.Test262.ClassicForLabel

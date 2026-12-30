import Test262SmIterationGcBody
import Test262SmGeneratorSyntaxGoal

/-!
Recognize scalar yields, saved local values, counted loops, with scope and arithmetic in nested yield and catch expressions. The lexer distinguishes loose equality and assignment, and a raw directive from a cooked string. Every operand after return, throw or yield is subject to the line-terminator restriction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmIterationGc
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V Store key num str flag ascii unpack repack)
open GeneratorControl (Flow Trace drive Exit injected)
open YieldDelegate (Request)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open SmGeneratorSyntax (directive)

def eq := Lexeme.word "=="
def lt := Lexeme.word "<"

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '\n',_ => some (.space true,cs)
  | '=','='::'='::_ => none
  | '=','='::more => some (.symbol eq,more)
  | '<','='::_ | '<','!'::_ | '<','<'::_ => none
  | '<',_ => some (.symbol lt,cs)
  | _,_ => SmGeneratorSyntax.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
def lex := SmScanner.lex scheme

def scalar : Tokens → Option (V × Tokens)
  | ⟨.number n,_⟩::ts => some (num n,ts)
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ⟨.word "NaN",_⟩::ts => some (nan,ts)
  | ⟨.str s,_⟩::ts => some (text s,ts)
  | _ => none

def values (closing : Lexeme) : Nat → Tokens → Option (List V × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← scalar ts
    if let some t := take [closing] t then return ([x],t)
    let (xs,t) ← values closing n (← take [.comma] t)
    pure (x::xs,t)

def stmt (xs : List Lexeme) (ts : Tokens) := do AsyncFromSync.finish (← take xs ts)
def afterWord (word : String) (ts : Tokens) := do tight (← take [.word word] ts)
def endCall := stmt [.rp]

def funName : Tokens → Option Tokens
  | ⟨.word x,_⟩::t => do
    let 'g'::a::tail := bytes x | none
    guard ((a::tail).all digit)
    pure t
  | _ => none

def oneOperand (ts : Tokens) : Option (V × Tokens) := do
  let (v,t) ← scalar ts
  pure (v,← AsyncFromSync.finish t)

def plusOperand (ts : Tokens) : Option (Expression × Tokens) := do
  let (a,t) ← numberToken (← take [.lp] ts)
  let (b,t) ← numberToken (← afterWord "yield" (← take [.plus,.lp] t))
  let (c,t) ← numberToken (← take [.rp,.plus] t)
  guard (a < 10 && c < 10)
  pure (⟨a,b,c⟩,← take [.rp] t)

def innerOperand (ts : Tokens) : Option (Expression × Tokens) := do
  let (expr,t) ← plusOperand (← afterWord "yield" (← take [.lp] ts))
  pure (expr,← take [.rp] t)

def addition (ts : Tokens) : Option ((Expression × Expression) × Tokens) := do
  let (a,t) ← innerOperand (← afterWord "return" ts)
  let (b,t) ← innerOperand (← take [.plus] t)
  pure ((a,b),← AsyncFromSync.finish t)

def tryOperands (ts : Tokens) : Option (Direct × Tokens) := do
  let t ← take [.word "try",.lc] ts
  if let some t := afterWord "throw" t then
    let (a,t) ← innerOperand t
    let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp,.word "typeof",.word "e",
      eq,.str (ascii "object"),.rp] (← AsyncFromSync.finish t)
    let t ← stmt [.word "e"] (← afterWord "throw" t)
    let (b,t) ← innerOperand (← take [.word "e",.plus] (← afterWord "return" t))
    return (.catchAdd a b,← take [.rc] (← AsyncFromSync.finish t))
  let ((a,b),t) ← addition t
  let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc] t
  let t ← stmt [.word "e"] (← afterWord "throw" t)
  pure (.rethrow a b,← take [.rc] t)

def yieldValues : Nat → Tokens → Option (List V × Tokens)
  | 0,_ => none
  | n+1,ts => do
    if let some t := afterWord "yield" ts then
      let (v,t) ← oneOperand t
      let (vs,t) ← yieldValues n t
      return (v::vs,t)
    pure ([],ts)

def localVar (ts : Tokens) : Option (Direct × Tokens) := do
  let t ← take [.word "var",.word "x",.eq] ts
  if let some t := afterWord "yield" t then
    let (a,t) ← oneOperand t
    let (rest,t) ← yieldValues 8 t
    return (.save a rest,← stmt [.word "x"] (← afterWord "return" t))
  let (x,t) ← oneOperand t
  let t ← stmt [.word "x"] (← afterWord "yield" t)
  let (y,t) ← scalar (← take [.word "with",.lp,.lc,.word "x",.colon] t)
  let t ← stmt [.word "x"] (← afterWord "yield" (← take [.rc,.rp,.lc] t))
  pure (.scoped x y,← stmt [.word "x"] (← afterWord "yield" (← take [.rc] t)))

def increment (ts : Tokens) := do take [.increment,.rp,.lc] (← tight ts)

def direct (ts : Tokens) : Option (Direct × Tokens) := do
  if (take [.word "try"] ts).isSome then return ← tryOperands ts
  if (take [.word "var"] ts).isSome then return ← localVar ts
  if let some t := take [.word "for",.lp,.word "var",.word "x",.eq,.number 0,.semi,.word "x",lt] ts then
    let (n,t) ← numberToken t
    let t ← increment (← take [.semi,.word "x"] t)
    return (.loop n,← take [.rc] (← stmt [.word "x"] (← afterWord "yield" t)))
  if let some t := afterWord "yield" ts then
    if let some (a,t) := plusOperand t then
      let t ← AsyncFromSync.finish t
      if let some t := afterWord "yield" t then
        let (b,t) ← plusOperand t
        return (.two a b,← AsyncFromSync.finish t)
      return (.single a false,t)
    if let some (a,t) := oneOperand t then
      if let some t := stmt [.word "$262",.dot,.word "gc",.lp,.rp] t then
        let (b,t) ← oneOperand (← afterWord "yield" t)
        return (.collection a b,t)
  if let some t := afterWord "return" ts then
    if let some (a,t) := plusOperand t then return (.single a true,← AsyncFromSync.finish t)
    if let some ((a,b),t) := addition ts then return (.sum a b,t)
  let (vs,t) ← yieldValues 8 ts
  if let some t := afterWord "return" t then
    let (v,t) ← oneOperand t
    return (.plain vs (some v),t)
  pure (.plain vs none,t)

end JsProof.Test262.SmIterationGc

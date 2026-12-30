import Test262SmStrictSyntaxCompile
import TestNegativeRawGrammar
import Test262EvalResultTransfer

/-!
Parse the actual direct eval and bounded loop in the outer Script. Each input string is decoded as a second grammar. The same-line for in the last four strings is a syntax violation even before checking restricted names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictRebind
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open TryCatch (World)
open SmStrictSyntax (Shape Decoded analyze mode decoded_iff Id)


def less := Lexeme.word "#lt"

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (JsProof.Test262.Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '<','!'::_ | '<','<'::_ | '<','='::_ => none
  | '<',_ => some (.symbol less,cs)
  | _,_ => SmGeneratorSyntax.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

abbrev Program := List Text

def codes : Nat → Tokens → Option (Program × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← textToken ts
    if let some more := take [.comma] t then
      let (xs,t) ← codes n more
      return (x::xs,t)
    pure ([x],t)

def parse (ts : Tokens) : Option Program := do
  let (items,t) ← codes 32 (← take [.word "var",.word "BadSyntaxStrings",.eq,.lb] ts)
  let t ← take [.rb,.semi,.word "function",.word "testString",.lp,.word "s",.comma,.word "i",.rp,
    .lc,.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,.word "function",.lp,
    .rp,.lc,.word "eval",.lp,.word "s",.rp,.semi,.rc,.rp,.semi,.rc] t
  let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",less,
    .word "BadSyntaxStrings",.dot,.word "length",.semi,.word "i"] t
  let [] ← take [.increment,.rp,.word "testString",.lp,.word "BadSyntaxStrings",.lb,.word "i",
    .rb,.comma,.word "i",.rp,.semi] (← tight t) | none
  pure items

inductive Reason where
  | binding (name : Id)
  | adjacent (name : Id)

def permitted : String → Bool
  | "g" | "foo1" | "foo2" | "foo3" | "foo4" | "foo5" | "foo6" | "foo7" | "foo8"
  | "foo9" | "foo10" | "foo11" | "foo12" | "foo13" | "foo14" | "foo15" => true
  | _ => false

def keyword : Tokens → Option (String × Tokens)
  | ⟨.word "let",_⟩::t => some ("let",t)
  | ⟨.word "var",_⟩::t => some ("var",t)
  | ⟨.word "const",_⟩::t => some ("const",t)
  | _ => none

def assignment (ts : Tokens) : Option Tokens := do
  let (_,t) ← numberToken (← take [.eq] ts)
  take [.semi] t

def iteration (ts : Tokens) : Option Tokens := do
  if let some t := take [.word "in",.lc,.word "a",.colon] ts then
    let (_,t) ← numberToken t
    return ← take [.rc,.rp] t
  let (_,t) ← numberToken (← take [.word "of",.lb] ts)
  let (_,t) ← numberToken (← take [.comma] t)
  let (_,t) ← numberToken (← take [.comma] t)
  take [.rb,.rp] t

def binding (ts : Tokens) : Option (Reason × Tokens) := do
  if let some t := take [.word "try",.lc,.rc,.word "catch",.lp] ts then
    let (n,t) ← SmStrictSyntax.id t
    return (.binding n,← take [.rp,.lc,.rc] t)
  if let some t := take [.word "for",.lp] ts then
    let (_,t) ← keyword t
    let (n,t) ← SmStrictSyntax.id t
    let t ← (assignment t >>= take [.semi,.rp]) <|> iteration t
    return (.binding n,← take [.lc,.word "foo",.lp,.rp,.semi,.rc] t)
  let (_,t) ← keyword ts
  let (n,t) ← SmStrictSyntax.id t
  let t ← assignment t
  pure (.binding n,(take [.word "foo",.lp,.rp,.semi] t).getD t)

def adjacent (ts : Tokens) : Option (Reason × Tokens) := do
  let t ← tight (← take [.word "return"] ts)
  let (close,t) ← match t with
    | ⟨.lb,_⟩::u => some (Lexeme.rb,u)
    | ⟨.lp,_⟩::u => some (Lexeme.rp,u)
    | _ => none
  let (n,t) ← SmStrictSyntax.id t
  let (other,t) ← SmStrictSyntax.id (← take [.word "for",.lp] (← tight t))
  guard (decide (other = n))
  pure (.adjacent n,← take [close,.semi] (← iteration t))

def inner : Shape Reason := fun _ ts => do
  let ⟨.word fn,_⟩::t ← take [.word "function"] ts | none
  guard (permitted fn)
  let t ← take [.lp,.rp,.lc,SmGeneratorSyntax.directive,.semi] t
  let (why,t) ← binding t <|> adjacent t
  let [] ← take [.rc] t | none
  pure why

end JsProof.Test262.SmStrictRebind

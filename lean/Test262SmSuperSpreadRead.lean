import Test262SmSuperSpreadArray

/-!
Read contiguous ellipses, array literal, rest parameter and explicit super spread. The default constructor script defines a throwing generator but does not syntactically invoke it. Preserve every argument and each independent expected operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSpread
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open Objects.Iteration

def dots := Lexeme.word "#..."
def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '.','.'::'.'::rest => some (.symbol dots,rest)
  | _,_ => SmGeneratorSyntax.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

structure Child where
  name : String
  actuals : List Nat
  deriving Lean.ToExpr

inductive Family where
  | implicit (poison : Text) (child : Child)
  | explicit (literal rest : Child)
  deriving Lean.ToExpr

structure Program where
  name : String
  expected : List Nat
  family : Family
  deriving Lean.ToExpr

def cls : Tokens → Option (String × Tokens)
  | ⟨.word name,_⟩::t => do guard (Classes.Derived.eligible name);pure (name,t)
  | _ => none

def number := SmSuperDispatch.number

def same (id : String) (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word "assert",.dot,.word "sameValue",.lp,.word id,.comma] t)
  pure (n,← take [.rp,.semi] t)

def values : Nat → Tokens → Option (List Nat × Tokens)
  | 0,t => some ([],t)
  | n+1,t => do
    let (x,t) ← number t
    let t ← if n == 0 then pure t else take [.comma] t
    let (xs,t) ← values n t
    pure (x::xs,t)

def base (triple : Bool) (ts : Tokens) : Option ((String × List Nat) × Tokens) := do
  let (name,t) ← cls (← take [.word "class"] ts)
  let t ← take [.lc,.word "constructor",.lp,.word "a",.comma,.word "b"] t
  let t ← if triple then take [.comma,.word "c"] t else pure t
  let (a,t) ← same "a" (← take [.rp,.lc] t)
  let (b,t) ← same "b" t
  if triple then
    let (c,t) ← same "c" t
    let t ← take [.word "this",.dot,.word "calledBase",.eq,.word "true",.semi,.rc,.rc] t
    return ((name,[a,b,c]),t)
  pure ((name,[a,b]),← take [.rc,.rc,.semi] t)

def header (parent : String) (ts : Tokens) : Option (String × Tokens) := do
  let (name,t) ← cls (← take [.word "class"] ts)
  guard (name != parent)
  pure (name,← take [.word "extends",.word parent,.lc] t)

def implicitBody (ts : Tokens) : Option Program := do
  let t ← take [.word "Array",.dot,.word "prototype",.lb,.word "Symbol",.dot,
    .word "iterator",.rb,.eq,.word "function",.star,.lp,.rp,.lc,.word "throw"] ts
  let (msg,t) ← textToken (← take [.word "new",.word "Error",.lp] (← tight t))
  let ((name,expected),t) ← base false (← take [.rp,.semi,.rc,.semi] t)
  let (child,t) ← header name t
  let (args,t) ← values 2 (← take [.rc,.semi,.word "new",.word child,.lp] t)
  let [] ← take [.rp,.semi] t | none
  pure ⟨name,expected,.implicit msg ⟨child,args⟩⟩

def oneChild (parent : String) (rest : Bool) (ts : Tokens) : Option (Child × Tokens) := do
  let (child,t) ← header parent ts
  let t ← take [.word "constructor",.lp] t
  let t ← if rest then take [dots] t else pure t
  let (formal,t) ← cls t
  let t ← take [.rp,.lc,.word "super",.lp,dots,.word formal,.rp,.semi,.rc,.rc] t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "new",.word child,.lp] t
  let (xs,t) ← values 3 (← if rest then pure t else take [.lb] t)
  let t ← if rest then pure t else take [.rb] t
  let t ← take [.rp,.dot,.word "calledBase",.comma,.word "true",.rp,.semi] t
  pure (⟨child,xs⟩,t)

def explicitBody (ts : Tokens) : Option Program := do
  let ((name,expected),t) ← base true ts
  let (literal,t) ← oneChild name false t
  let (rest,[]) ← oneChild name true t | none
  guard (literal.name != rest.name)
  pure ⟨name,expected,.explicit literal rest⟩

def parse (ts : Tokens) : Option Program := implicitBody ts <|> explicitBody ts

end JsProof.Test262.SmSuperSpread

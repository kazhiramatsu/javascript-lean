import Test262SmClassPrototypeInspect

/-!
The two class forms fix the target of each constructor and the identities of all four callbacks. Preserve every numeric RHS. The second constructor omits the preventExtensions argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassStrict
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)

open SmClassPrototype (same endCheck verify verify_iff)

abbrev piece := SmSuperSpread.piece
abbrev scheme := SmSuperSpread.scheme
abbrev lex := SmSuperSpread.lex

structure Program where
  bodyDecl : Nat
  bodyExpr : Nat
  keyDecl : Nat
  keyExpr : Nat
  baseDecl : Nat
  baseExpr : Nat
  deriving Lean.ToExpr

inductive Site where
  | ctor | methodName | heritage

structure Attempt where
  site : Site
  expression : Bool
  argument : Bool
  literal : Nat

def schedule (p : Program) : List Attempt :=
  [⟨.ctor,false,true,p.bodyDecl⟩,⟨.ctor,true,false,p.bodyExpr⟩,
   ⟨.methodName,false,true,p.keyDecl⟩,⟨.methodName,true,true,p.keyExpr⟩,
   ⟨.heritage,false,true,p.baseDecl⟩,⟨.heritage,true,true,p.baseExpr⟩]

def write (argument : Bool) (t : Tokens) := do
  let t ← take [.word "Object",.dot,.word "preventExtensions",.lp] t
  let t ← if argument then take [.lc,.rc] t else pure t
  SmSuperSpread.number (← take [.rp,.dot,.word "prop",.eq] t)

def ctor : List Lexeme := [.word "constructor",.lp,.rp,.lc]
def enter (expression : Bool) (name : String) : List Lexeme :=
  if expression then [.word "var",.word name,.eq,.word "class"] else
    [.word "class",.word name]

def tailClass (expression : Bool) (t : Tokens) :=
  if expression then finish t else some t

def construction (expression : Bool) (t : Tokens) : Option (Nat × Tokens) := do
  let name := if expression then "aExpr" else "a"
  let (v,t) ← write (!expression) (← take (enter expression name ++ [.lc] ++ ctor) t)
  let t ← tailClass expression (← take [.rc,.rc] (← finish t))
  let t ← take [.word "new",.word name,.lp,.rp] (← SmClassPrototype.throws t)
  pure (v,← endCheck t)

def callback (base expression : Bool) :=
  (if base then "shouldThrowHeritage" else "shouldThrowCPN") ++
    if expression then "Expr" else ""

def wrapper (base expression : Bool) (t : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "function",.word (callback base expression),.lp,.rp,.lc] t
  let t ← take (enter expression "b") t
  let t ← if base then take [.word "extends",.lp] t else take [.lc,.lb] t
  let (v,t) ← write true t
  let t ← if base then take [.rp,.lc] t else take [.rb,.lp,.rp,.lc,.rc] t
  let t ← tailClass expression (← take (ctor ++ [.rc,.rc]) t)
  pure (v,← take [.rc] t)

def check (base expression : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word (callback base expression)] t
  endCheck t

def pair (base : Bool) (t : Tokens) : Option (Nat × Nat × Tokens) := do
  let (a,t) ← wrapper base false t
  let (b,t) ← wrapper base true t
  pure (a,b,← check base true (← check base false t))

def parse (t : Tokens) : Option Program := do
  let (a,b) ← construction false t
  let (c,d) ← construction true b
  let (e,f,t) ← pair false d
  let (g,h,t) ← pair true t
  guard t.isEmpty
  pure ⟨a,c,e,f,g,h⟩

end JsProof.Test262.SmClassStrict

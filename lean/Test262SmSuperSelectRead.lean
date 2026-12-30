import Test262SmSuperHomeRealm

/-!
Both programs evaluate a super reference at a method home. Distinguish constructor invocation from a regular method call and preserve the prototype update at its actual location.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSelect
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration

open SmSuperDelete (method same endCheck newCall)
open SmSuperHome (parent child)
abbrev lex := SmSuperSpread.lex

inductive ClassName where
  | base | mid | derived
  deriving Lean.ToExpr, DecidableEq

inductive Program where
  | construct (expected : ClassName)
  | change (first second expected1 expected2 : Bool)
  deriving Lean.ToExpr

def expected : Tokens → Option (ClassName × Tokens)
  | ⟨.word "Base",_⟩::t => some (.base,t)
  | ⟨.word "Mid",_⟩::t => some (.mid,t)
  | ⟨.word "Derived",_⟩::t => some (.derived,t)
  | _ => none

def construct (ts : Tokens) : Option Program := do
  let t ← child [.word "class",.word "Mid"] "Base" (← take [.rc] (← parent "Base" ts))
  let t ← tight (← take [.word "return"] (← method "f" t))
  let t ← finish (← take [.word "new",.word "super",.dot,.word "constructor",.lp,.rp] t)
  let t ← child [.word "class",.word "Derived"] "Mid" (← take [.rc,.rc] t)
  let t ← newCall "Derived" (← take [.rc,.word "let",.word "d",.eq] t)
  let t ← finish (← take [.word "var",.word "df",.eq,.word "d",.dot,.word "f",.lp,.rp] t)
  let (k,t) ← expected (← take [.word "df",.dot,.word "constructor",.comma] (← same t))
  let [] ← endCheck t | none
  pure (.construct k)

def boolean : Tokens → Option (Bool × Tokens)
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def member (t : Tokens) : Option (Bool × Tokens) := do
  let t ← tight (← take [.word "return"] (← method "test" t))
  let (b,t) ← boolean t
  pure (b,← take [.rc,.rc] (← finish t))

def check (computed : Bool) (t : Tokens) : Option (Bool × Tokens) := do
  let t ← SmSuperPattern.member (← same t) computed "test"
  let (b,t) ← boolean (← take [.lp,.rp,.comma] t)
  pure (b,← endCheck t)

def change (ts : Tokens) : Option Program := do
  let (x,t) ← member (← parent "base" ts)
  let (y,t) ← member (← take [.word "let",.word "standin",.eq,.lc] t)
  let t ← child [.word "class",.word "derived"] "base" (← finish t)
  let (a,t) ← check false (← method "test" t)
  let t ← finish (← take [.word "Object",.dot,.word "setPrototypeOf",.lp,.word "derived",
    .dot,.word "prototype",.comma,.word "standin",.rp] t)
  let (b,t) ← check true t
  let [] ← finish (← take [.rc,.rc,.word "new",.word "derived",.lp,.rp,.dot,
    .word "test",.lp,.rp] t) | none
  pure (.change x y a b)

def parse (ts : Tokens) :=
  if (take [.word "class",.word "Base"] ts).isSome then construct ts else change ts

end JsProof.Test262.SmSuperSelect

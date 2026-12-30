import Test262SmClassPrototypeLoop
import Test262SmSuperSpreadCtor

/-!
Parse both eval strings independently. Retain all assigned flags and expected prototypes, distinguish declaration and expression forms, and consume both complete iteration bodies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassHeritage
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)
open SmClassPrototype (Loop loop loop_iff)

abbrev piece := SmClassPrototype.piece
abbrev scheme := SmClassPrototype.scheme
abbrev lex := SmClassPrototype.lex

inductive Parent where
  | object | function | nullLiteral | base | basePrototype
  deriving Lean.ToExpr

structure Pair where
  constructor : Parent
  prototype : Parent
  deriving Lean.ToExpr

structure Flags where
  method : Bool
  staticMethod : Bool
  overrideValue : Text
  deriving Lean.ToExpr

structure Program where
  declaration : Text
  expression : Text
  ordinary : Pair
  withNull : Pair
  methods : Flags
  derived : Text
  derivedExpr : Text
  reset : Flags
  heritage : Pair
  expected : Flags
  string1 : Text
  string2 : Text
  invalidPrototype : Text
  deriving Lean.ToExpr

def ctor : List Lexeme := [.lc,.word "constructor",.lp,.rp,.lc,.rc,.rc]
def prototype : List Lexeme := [.dot,.word "prototype"]

def evalTrial (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← textToken (← take [.word "eval",.lp] (← SmClassPrototype.throws t))
  pure (s,← endCheck (← take [.rp] t))

def inner (par : Bool) (t : Tokens) : Option Unit := do
  let t ← if par then take [.lp] t else pure t
  let t ← take [.word "class",.word "a",.word "extends",.word "Math",.dot,.word "sin"] t
  let t ← take ctor t
  let t ← if par then take [.rp] t else pure t
  guard t.isEmpty

def accepted (par : Bool) (s : Text) := ((SmStrictSyntax.tokens s).bind (inner par)).isSome
def Parsed (par : Bool) (s : Text) := ∃ t, SmStrictSyntax.tokens s = some t ∧
  SmStrictSyntax.Spelled s t ∧ inner par t = some ()

theorem accepted_iff {par s} : accepted par s = true ↔ Parsed par s := by
  constructor
  · intro ok
    unfold accepted at ok
    cases hit : (SmStrictSyntax.tokens s).bind (inner par) with
    | none => rw [hit] at ok;cases ok
    | some u =>
      cases u
      obtain ⟨_,tokens,bodies⟩ := unpack hit
      exact ⟨_,tokens,SmStrictSyntax.spelled tokens,bodies⟩
  · rintro ⟨_,tokens,_,bodies⟩
    unfold accepted
    exact congrArg Option.isSome (repack tokens bodies)

def parent (withBase : Bool) (t : Tokens) : Option (Parent × Tokens) := do
  if let some u := take [.word "null"] t then return (.nullLiteral,u)
  if let some u := take [.word "Object",.dot,.word "prototype"] t then return (.object,u)
  if let some u := take [.word "Function",.dot,.word "prototype"] t then return (.function,u)
  guard withBase
  let u ← take [.word "base"] t
  if let some v := take prototype u then return (.basePrototype,v)
  pure (.base,u)

def query (x : String) (proto withBase : Bool) (t : Tokens) : Option (Parent × Tokens) := do
  let t ← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word x] (← same t)
  let t ← if proto then take prototype t else pure t
  let (p,t) ← parent withBase (← take [.rp,.comma] t)
  pure (p,← endCheck t)

def queries (x : String) (withBase : Bool) (t : Tokens) : Option (Pair × Tokens) := do
  let (c,t) ← query x false withBase t
  let (p,t) ← query x true withBase t
  pure (⟨c,p⟩,t)

def forPair (x y : String) := take [.word "for",.lp,.word "let",.word "extension",.word "of",
  .lb,.word x,.comma,.word y,.rb,.rp,.lc]

def overrides (t : Tokens) : Option (Text × Tokens) := do
  let (v,t) ← textToken (← take [.word "override",.lp,.rp,.lc,.word "overrideCalled",.eq] t)
  pure (v,← take [.rc,.rc] (← finish t))

def baseBody (t : Tokens) : Option (Flags × Tokens) := do
  let t ← take [.word "var",.word "baseMethodCalled",.semi,.word "var",
    .word "staticMethodCalled",.semi,.word "var",.word "overrideCalled",.semi] t
  let t ← take [.word "class",.word "base",.lc,.word "constructor",.lp,.rp,.lc,.rc,.semi,
    .word "method",.lp,.rp,.lc,.word "baseMethodCalled",.eq] t
  let (m,t) ← booleanToken t
  let (s,t) ← booleanToken (← take [.rc,.word "static",.word "staticMethod",.lp,.rp,
    .lc,.word "staticMethodCalled",.eq] (← finish t))
  let (v,t) ← overrides (← take [.rc] (← finish t))
  pure (⟨m,s,v⟩,t)

def derivedBody (t : Tokens) : Option (Text × Tokens) := do
  overrides (← take [.word "extends",.word "base",.lc,.word "constructor",.lp,.rp,.lc,
    .word "super",.lp,.rp,.semi,.rc,.semi] t)

def clearFlags (t : Tokens) : Option (Flags × Tokens) := do
  let (m,t) ← booleanToken (← take [.word "baseMethodCalled",.eq] t)
  let (s,t) ← booleanToken (← take [.semi,.word "staticMethodCalled",.eq] t)
  let (v,t) ← textToken (← take [.semi,.word "overrideCalled",.eq] t)
  pure (⟨m,s,v⟩,← finish t)

def checkMethod (name flagName : String) (t : Tokens) : Option Tokens := do
  let t ← take [.lp,.word "new",.word "extension",.lp,.rp,.rp,.dot,.word name,
    .lp,.rp,.semi] t
  take [.word flagName,.comma] (← same t)

def checks (t : Tokens) : Option (Flags × Tokens) := do
  let (m,t) ← booleanToken (← checkMethod "method" "baseMethodCalled" t)
  let (v,t) ← textToken (← checkMethod "override" "overrideCalled" (← endCheck t))
  let t ← take [.word "extension",.dot,.word "staticMethod",.lp,.rp,.semi] (← endCheck t)
  let (s,t) ← booleanToken (← take [.word "staticMethodCalled",.comma] (← same t))
  pure (⟨m,s,v⟩,← take [.rc] (← endCheck t))

def rejectHead (name : String) (expr : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word name,.lp,.rp,.lc] t
  if expr then take [.lp,.word "class",.word "extends"] t
    else take [.word "class",.word "Foo",.word "extends"] t

def rejectEnd (expr : Bool) (t : Tokens) : Option Tokens := do
  let t ← take ctor t
  if expr then take [.rc] (← finish (← take [.rp] t)) else take [.rc] t

def raised (name : String) :=
  take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.word name,.rp,.semi]

def parse (t : Tokens) : Option Program := do
  let (x,t) ← evalTrial t
  let (y,t) ← evalTrial t
  let t ← take ctor (← take [.word "class",.word "basic"] t)
  let t ← take ctor (← take [.word "class",.word "nullExtends",.word "extends",.word "null"] t)
  let t ← take ctor (← take [.word "var",.word "nullExtendsExpr",.eq,.word "class",
    .word "extends",.word "null"] t)
  let (b,t) ← queries "basic" false (← finish t)
  let (n,t) ← queries "extension" false (← forPair "nullExtends" "nullExtendsExpr" t)
  let (m,t) ← baseBody (← take [.rc] t)
  let (d,t) ← derivedBody (← take [.word "class",.word "derived"] t)
  let (e,t) ← derivedBody (← take [.word "var",.word "derivedExpr",.eq,.word "class"] t)
  let (r,t) ← clearFlags (← forPair "derived" "derivedExpr" (← finish t))
  let (p,t) ← queries "extension" true t
  let (z,t) ← checks t
  let (a,t) ← textToken (← rejectHead "nope" false t)
  let (w,t) ← textToken (← rejectHead "nopeExpr" true (← rejectEnd false t))
  let t ← raised "nopeExpr" (← raised "nope" (← rejectEnd true t))
  let (s,t) ← textToken (← take [.word "nope",.dot,.word "prototype",.eq] t)
  let t ← rejectEnd false (← take [.word "nope"] (← rejectHead "stillNo" false (← finish t)))
  let t ← rejectEnd true (← take [.word "nope"] (← rejectHead "stillNoExpr" true t))
  let [] ← raised "stillNoExpr" (← raised "stillNo" t) | none
  pure ⟨x,y,b,n,m,d,e,r,p,z,a,w,s⟩

end JsProof.Test262.SmClassHeritage

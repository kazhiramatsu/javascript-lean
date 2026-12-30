import Test262SmStrictFormalsRules
import ObjectGlobalBindingRules

/-!
The declaration reader separates the formal list from var-declared names. The two named expressions each assign to their own binding, one with an explicit directive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictBindings
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open Objects.TopLevel (Env Goal Cell)
open Negative.Bindings (Parameter boundNames)


abbrev lex := SmGeneratorSyntax.lex

structure Self where
  first : Nat
  outer : Nat
  second : Nat
  expected : Nat
  deriving Repr,Lean.ToExpr

inductive Program where
  | lexical (value : Nat)
  | formals (params locals : List String)
  | callee (p : Self)
  deriving Repr,Lean.ToExpr

def lexical (ts : Tokens) : Option Program := do
  let (v,t) ← numberToken (← take [.word "let",.word "let_declared",.semi,.word "let_declared",.eq] ts)
  let [] ← take [.semi] t | none
  pure (.lexical v)

def permitted : String → Bool
  | "a1" | "a2" | "a3" | "a4" | "a5" | "a6" | "a7" | "a8" | "a9"
  | "v1" | "v2" | "v3" | "v4" | "v5" | "v6" | "v7" | "v8" | "v9"
  | "eval" | "arguments" => true
  | _ => false

def names : Nat → Tokens → Option (List String × Tokens)
  | n+1,⟨.word x,_⟩::ts => do
    guard (permitted x)
    if let some more := take [.comma] ts then
      let (xs,t) ← names n more
      return (x::xs,t)
    pure ([x],ts)
  | _,_ => none

def formals (ts : Tokens) : Option Program := do
  let (ps,t) ← names 20 (← take [.word "function",.word "f",.lp] ts)
  let (xs,t) ← names 20 (← take [.rp,.lc,SmGeneratorSyntax.directive,.semi,.word "var"] t)
  let [] ← take [.semi,.rc] t | none
  pure (.formals ps xs)

def expression (localName inner : String) (strict : Bool) (ts : Tokens) :
    Option (Nat × Tokens) := do
  let t ← take [.word "var",.word localName,.eq,.word "function",.word inner,.lp,.rp,.lc] ts
  let t ← if strict then take [SmGeneratorSyntax.directive,.semi] t else some t
  let (n,t) ← numberToken (← take [.word inner,.eq] t)
  pure (n,← take [.semi,.rc,.semi] t)

def callee (ts : Tokens) : Option Program := do
  let (a,t) ← expression "f" "assignSelfStrict" true ts
  let (o,t) ← numberToken (← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.word "f",.rp,.semi,.word "var",.word "assignSelf",.eq] t)
  let (b,t) ← expression "f2" "assignSelf" false (← take [.semi] t)
  let (e,t) ← numberToken (← take [.word "f2",.lp,.rp,.semi,.word "assert",.dot,.word "sameValue",
    .lp,.word "assignSelf",.comma] t)
  let [] ← take [.rp,.semi] t | none
  pure (.callee ⟨a,o,b,e⟩)

def parse (ts : Tokens) : Option Program := lexical ts <|> formals ts <|> callee ts

end JsProof.Test262.SmStrictBindings

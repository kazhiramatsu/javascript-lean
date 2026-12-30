import Test262SmStrictFormalsRules

/-!
The parser accepts the supported declaration, expression and setter forms as distinct productions. A getter or unknown body never counts as an expected error. The name of a setter property is not part of its binding list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictFormals
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)
open SmStrictSyntax (Shape Request Probe Decoded analyze mode prologue)
open Negative.Bindings (Parameter Definition boundNames arity CorrectArity simple simple_iff Simple distinct_iff signatureOk Signature)

abbrev lex := SmGeneratorSyntax.lex
abbrev scheme := SmGeneratorSyntax.scheme
abbrev piece := SmGeneratorSyntax.piece
abbrev Program := SmStrictSyntax.Program
abbrev parse := SmStrictSyntax.parse

def permitted : String → Bool
  | "a" | "b" | "c" | "d" | "e" | "f" | "g" | "h" | "x" | "y" | "z"
  | "eval" | "arguments" => true
  | _ => false

def name : Tokens → Option (String × Tokens)
  | ⟨.word x,_⟩::ts => if permitted x then some (x,ts) else none
  | _ => none

def pattern : Tokens → Option (Parameter × Tokens)
  | ⟨.lb,_⟩::ts => do
    let (x,t) ← name ts
    if let some rest := take [.rb] t then return (.pattern [x],rest)
    let (y,t) ← name (← take [.comma] t)
    pure (.pattern [x,y],← take [.rb] t)
  | ⟨.lc,_⟩::ts => do
    let (x,t) ← name (← take [.word "x",.colon] ts)
    pure (.pattern [x],← take [.rc] t)
  | ts => do
    let (x,t) ← name ts
    pure (.simple x,t)

def parameters : Nat → Tokens → Option (List Parameter × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← pattern ts
    if let some t := take [.comma] t then
      let (xs,t) ← parameters n t
      return (x::xs,t)
    pure ([x],t)

def list (ts : Tokens) : Option (List Parameter × Tokens) := do
  let t ← take [.lp] ts
  if let some rest := take [.rp] t then return ([],rest)
  let (xs,t) ← parameters (t.length+1) t
  pure (xs,← take [.rp] t)

def body (ts : Tokens) : Option (Bool × Tokens) := do
  if let some more := take [SmGeneratorSyntax.directive] ts then
    return (true,← finish more)
  pure (false,ts)

def method (strict : Bool) (ts : Tokens) : Option Form := do
  let ts ← take [.lp,.lc,.word "set",.word "x"] ts
  let (params,ts) ← list ts
  let (own,ts) ← body (← take [.lc] ts)
  let [] ← finish (← take [.rc,.rc,.rp] ts) | none
  pure ⟨strict,own,.setter,none,params⟩

def functionForm : Shape Form := fun strict ts => do
  if let some _ := take [.lp,.lc] ts then return ← method strict ts
  let (expr,ts) := match take [.lp] ts with
    | some rest => (true,rest)
    | none => (false,ts)
  let ts ← take [.word "function"] ts
  let (label,ts) := match name ts with
    | some (x,r) => (some x,r)
    | none => (none,ts)
  guard (expr || label.isSome)
  let (params,ts) ← list ts
  let (own,ts) ← body (← take [.lc] ts)
  let ts ← take [.rc] ts
  let ts ← if expr then take [.rp] ts else pure ts
  let [] ← finish ts | none
  pure ⟨strict,own,.function,label,params⟩

structure Dynamic where
  directive : Bool
  args : List Text
  deriving Repr

-- A direct eval contains one call with string arguments. Parameters are
-- subsequently decoded from their combined list, not from a source label.
def dynamic : Shape Dynamic := fun directive ts => do
  let (a,ts) ← textToken (← take [.word "Function",.lp] ts)
  let (b,ts) ← textToken (← take [.comma] ts)
  if let some t := take [.comma] ts then
    let (c,t) ← textToken t
    let [] ← finish (← take [.rp] t) | none
    return ⟨directive,[a,b,c]⟩
  let [] ← finish (← take [.rp] ts) | none
  pure ⟨directive,[a,b]⟩

end JsProof.Test262.SmStrictFormals

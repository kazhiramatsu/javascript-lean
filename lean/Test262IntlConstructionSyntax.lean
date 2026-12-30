import ObjectIntlConstruction
import Test262PromiseMethodLex

/-!
A shared reader for Intl service constructors. Capture argument syntax, distinguish a direct call, a .call invocation and a new expression. Keep the label bound to the actual service; two sides of an identity assertion may name different constructors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlConstruction
open Values Objects

open Objects.Intl (Service Request)
abbrev Tokens := Runtime.Tokens
def lexAll := PromiseMethod.lexAll

inductive Argument where
  | empty | text (x : Text) | array (x : Text) | undefinedThis
  deriving Repr, Lean.ToExpr

inductive Action where
  | throws (typeChecked : Bool) (attempts : List Argument) (helper : Bool)
  | constructorParent
  | back (expected : Service)
  | instanceParent (args : Request) (expected : Service)
  | extensible (args : Request) (expected : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  service : Service
  test : Action
  deriving Repr, Lean.ToExpr

def Program.helper (p : Program) : Bool :=
  match p.test with
  | .throws _ _ helper => helper
  | _ => false

namespace Read
open PromiseMethod (take message)
open JsProof.Test262.Runtime (Lexeme)
def ascii (x : String) : Text := (bytes x).map Char.toNat
def assertion : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]
def parent := assertion ++ [.word "Object",.dot,.word "getPrototypeOf",.lp]
def attempt : List Lexeme := [.word "assert",.dot,.word "throws",.lp,
  .word "TypeError",.comma,.word "function",.lp,.rp,.lc]
def service (ts : Tokens) : Option (Service × Tokens) := do
  let ⟨.word name,_⟩::t ← take [.word "Intl",.dot] ts | none
  let s ← Service.parse name
  guard (s.name = name)
  return (s,t)

def request : Tokens → Option (Request × Tokens)
  | ⟨.rp,_⟩::ts => some (.omitted,ts)
  | ⟨.str name,_⟩::⟨.rp,_⟩::ts => do
    if name = ascii "en" then return (.tag "en",ts)
    guard (name = ascii "de")
    return (.tag "de",ts)
  | ts => do
    let rest ← take [.word "undefined",.comma,.lc,.word "type",.colon,
      .str (ascii "language"),.rc,.rp] ts
    return (.language,rest)

def instanceExpr (ts : Tokens) : Option (Service × Request × Tokens) := do
  let (s,t) ← service (← take [.word "new"] ts)
  let (r,t) ← request (← take [.lp] t)
  return (s,r,t)

def argument : Tokens → Option (Argument × Tokens)
  | ⟨.lp,_⟩::⟨.rp,_⟩::t => some (.empty,t)
  | ⟨.lp,_⟩::⟨.str x,_⟩::⟨.rp,_⟩::t => some (.text x,t)
  | ⟨.lp,_⟩::⟨.lb,_⟩::⟨.str x,_⟩::⟨.rb,_⟩::⟨.rp,_⟩::t => some (.array x,t)
  | t => do return (.undefinedThis,← take [.dot,.word "call",.lp,.word "undefined",.rp] t)

def denied (ts : Tokens) : Option (Service × Argument × Tokens) := do
  let (s,t) ← service (← take attempt ts)
  let (a,t) ← argument t
  return (s,a,← message (← take [.semi,.rc] t))

def attempts (s : Service) : Nat → Tokens → Option (List Argument × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let some (other,a,t) := denied ts | return ([],ts)
    guard (s = other)
    let (tail,t) ← attempts s n t
    return (a::tail,t)

def loop (s : Service) (ts : Tokens) : Option Unit := do
  let t ← take ([.word "testWithIntlConstructors",.lp,.word "function",.lp,
    .word "Constructor",.rp,.lc,.word "var",.word "obj",.eq,.word "new",
    .word "Constructor",.lp,.rp,.semi] ++ attempt) ts
  let (name,t) ← service t
  guard (s = name)
  let t ← message (← take [.dot,.word "call",.lp,.word "obj",.rp,.rc] t)
  let [] ← take [.rc,.rp,.semi] t | none

def prefixType (ts : Tokens) : Option (Service × Tokens) := do
  let (s,t) ← service (← take (assertion ++ [.word "typeof"]) ts)
  return (s,← message (← take [.comma,.str (ascii "function")] t))

def withoutNew (ts : Tokens) : Option Program := do
  let prefixCheck := prefixType ts
  let (s,a,t) ← denied ((prefixCheck.map Prod.snd).getD ts)
  if let some (first,_) := prefixCheck then guard (first = s)
  let (rest,t) ← attempts s 5 t
  let helper := !t.isEmpty
  if helper then loop s t
  return ⟨s,.throws prefixCheck.isSome (a::rest) helper⟩
end Read
end JsProof.Test262.IntlConstruction

import Test262EqualityThrowRun
import Test262EqualityIdentityRead

/-!
Every branch, catch binding and diagnostic suffix is parsed. The duplicate expression in the unreachable throw must have the same strict operator and both calls in order. Restricted productions preserve line breaks inside comments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityThrow
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open BinaryScript (World evaluate initial)
open AnnexProperty (allowed permit)

abbrev Tokens := Runtime.Tokens
def lex := StringPair.lex

namespace Read
open AsyncFromSync (take textToken)

def op (t : Tokens) : Option (Bool × Tokens) := do
  let (⟨true,neg⟩,t) ← EqualityIdentity.Read.operator t | none
  pure (neg,t)

def literal : Tokens → Option (V × Tokens)
  | ⟨.str s,_⟩::t => some (.primitive (.text s),t)
  | ⟨.number n,_⟩::t => some (num n,t)
  | _ => none

def input : Tokens → Option (Input × Tokens)
  | ⟨.word "e",_⟩::t => some (.localE,t)
  | t => do
    let (v,t) ← literal t
    pure (.literal v,t)

def inverted : Tokens → Bool × Tokens
  | ⟨.bang,_⟩::⟨.lp,_⟩::t => (true,t)
  | t => (false,t)

def guardTest (t : Tokens) : Option (Guard × Tokens) := do
  let (expected,t) := inverted (← take [.word "if",.lp] t)
  let (left,t) ← input t
  let (negative,t) ← op t
  let (right,t) ← input t
  let t ← if expected then take [.rp,.rp,.lc] t else take [.rp,.lc] t
  pure (⟨left,negative,right,expected⟩,t)

def invoke (t : Tokens) : Option (Bool × Tokens) := do
  let (negative,t) ← op (← take [.word "x",.lp,.rp] t)
  pure (negative,← take [.word "y",.lp,.rp] t)

inductive Extra where
  | none | caught | calls (negative : Bool)

def diagnostic (extra : Extra) (t : Tokens) : Option Tokens := do
  let t ← take [.word "new",.word "Test262Error",.lp] (← AsyncFromSync.start "throw" t)
  let (_,t) ← textToken t
  let t ← match extra with
    | .none => pure t
    | .caught => take [.plus,.lp,.word "e",.rp] t
    | .calls op => do
      let (other,t) ← invoke (← take [.plus,.lp] t)
      guard (other = op)
      take [.rp] t
  take [.rp,.semi,.rc] t

def declaration (name : String) (t : Tokens) : Option (V × Tokens) := do
  let t ← take [.word "var",.word name,.eq,.word "function",.lp,.rp,.lc] t
  let (v,t) ← literal (← AsyncFromSync.start "throw" t)
  pure (v,← take [.semi,.rc,.semi] t)

def catchHead := take [.word "catch",.lp,.word "e",.rp,.lc]
def tryHead := take [.word "try",.lc]

def calls (ts : Tokens) : Option Program := do
  let (x,t) ← declaration "x" ts
  let (y,t) ← declaration "y" t
  let (negative,t) ← invoke (← tryHead t)
  let t ← diagnostic (.calls negative) (← take [.semi] t)
  let (outer,t) ← guardTest (← catchHead t)
  let t ← take [.word "else",.lc] (← diagnostic .none t)
  let (inner,t) ← guardTest t
  let [] ← take [.rc,.rc] (← diagnostic .caught t) | none
  pure (.calls x y negative outer inner)

def block (t : Tokens) : Option ((V × Guard) × Tokens) := do
  let (v,t) ← literal (← AsyncFromSync.start "throw" (← tryHead t))
  let (q,t) ← guardTest (← catchHead (← take [.semi,.rc] t))
  pure ((v,q),← take [.rc] (← diagnostic .none t))

def literals : Nat → Tokens → Option (List (V × Guard))
  | 0,_ => none
  | fuel+1,t => do
    let (first,t) ← block t
    match t with
    | [] => pure [first]
    | _ => pure (first::(← literals fuel t))

end Read

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "var",_⟩::_ => Read.calls ts
  | _ => Program.literals <$> Read.literals 32 ts

end JsProof.Test262.EqualityThrow

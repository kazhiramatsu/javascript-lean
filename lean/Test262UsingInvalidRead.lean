import Test262UsingInvalidReject
import Test262UsingScopeRead

/-!
Read the callbacks through their closing braces. Every assertion must select the proper TypeError intrinsic and use the matching binding mode. A Symbol reference is legal exactly after the admitted var initializer. Reject missing methods expressed with another property key or an unrelated binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingInvalid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := AsyncFromSync.lexAll
namespace Read
open AsyncFromSync (take start textToken)
open GeneratorMeta (ascii)

def invalid : Tokens → Option (Bad × Tokens)
  | ⟨.word "true",_⟩::t => some (.bool true,t)
  | ⟨.word "false",_⟩::t => some (.bool false,t)
  | ⟨.number 1,_⟩::t => some (.one,t)
  | ⟨.word "s",_⟩::t => some (.symbol,t)
  | ⟨.str s,_⟩::t => if s = ascii "object" then some (.string,t) else none
  | _ => none

def member (t : Tokens) : Option (Member × Tokens) := do
  match t with
  | ⟨.word "null",_⟩::t => return (.nullish false,t)
  | ⟨.word "undefined",_⟩::t => return (.nullish true,t)
  | _ => let (x,t) ← invalid t; return (.invalid x,t)

def symbol (a : Bool) : Tokens → Option (Resources.Kind × Tokens)
  | ⟨.word "dispose",_⟩::t => some (.sync,t)
  | ⟨.word "asyncDispose",_⟩::t => if a then some (.async,t) else none
  | _ => none

def input (a : Bool) (t : Tokens) : Option (Input × Tokens) := do
  match take [.lc] t with
  | none =>
    let (x,t) ← invalid t
    return (.primitive x,t)
  | some t =>
    if let some u := take [.rc] t then return (.vacant,u)
    let (k,t) ← symbol a (← take [.lb,.word "Symbol",.dot] t)
    let (v,t) ← member (← take [.rb,.colon] t)
    return (.object k v,← take [.rc] t)

def unitHead (a : Bool) (t : Tokens) : Option Tokens := do
  if a then
    let t ← take [.word "await",.word "assert",.dot,.word "throwsAsync",.lp,.word "TypeError",
      .comma] t
    start "await" (← UsingScope.Read.asyncFunction t)
  else take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.word "function",
      .lp,.rp,.lc] t

def one (a : Bool) (t : Tokens) : Option (Input × Tokens) := do
  let fresh := take [.word "var",.word "s",.eq,.word "Symbol",.lp,.rp,.semi] t
  let t ← start "using" (← unitHead a (fresh.getD t))
  let (x,t) ← input a (← take [.word "x",.eq] t)
  guard (x.freshSymbol = fresh.isSome)
  let t ← take [.semi,.rc] t
  let t ← if let some u := take [.comma] t then do
    let (_,v) ← textToken u
    pure v
  else some t
  return (x,← take [.rp,.semi] t)

def done (a : Bool) (t : Tokens) : Bool :=
  if a then (take [.rc,.rp,.semi] t).any List.isEmpty else t.isEmpty

def series (a : Bool) : Nat → Tokens → Option (List Input)
  | 0,t => if done a t then some [] else none
  | n+1,t => do
    if done a t then return []
    let (x,t) ← one a t
    return x::(← series a n t)
end Read
end JsProof.Test262.UsingInvalid

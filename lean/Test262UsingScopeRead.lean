import Test262UsingScopeCell
import Test262LexicalInit
import Test262GeneratorMetaRealm

/-!
Inspect the source grammar, not file names. A non-awaited using can occur in an async body. Every callback, expression, delimiter and scope exit must be consumed. Require a tight await-using pair and reject line breaks after using, async and return, including within comments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := AsyncFromSync.lexAll

namespace Read
open AsyncFromSync (take start)
open LexicalInit (SiteKind)

def declaration (a : Bool) (t : Tokens) : Option (Bool × Tokens) := do
  let az := if a then start "await" t else none
  return (az.isSome,← take [.word "x",.eq] (← start "using" (az.getD t)))

def nullish : Tokens → Option (Bool × Tokens)
  | ⟨.word "null",_⟩ :: ⟨.semi,_⟩ :: rest => some (false,rest)
  | ⟨.word "undefined",_⟩ :: ⟨.semi,_⟩ :: rest => some (true,rest)
  | _ => none

def scope (a : Bool) (t : Tokens) : Option (SiteKind × Tokens) := do
  if a then return (.procedure,t)
  let (k,t) := LexicalInit.scope t
  guard (k ≠ .script)
  return (k,t)

def finish (a : Bool) (k : SiteKind) (t : Tokens) : Option Tokens :=
  if a then LexicalInit.endAssertion t else LexicalInit.close k t

def direct (a : Bool) (t : Tokens) : Option Program := do
  let (k,t) ← scope a t
  let prior := take [.word "x",.semi] t
  let (d,t) ← declaration a (prior.getD t)
  let t ← if prior.isSome then take [.word "null",.semi] t
      else take [.word "x",.plus,.number 1,.semi] t
  let [] ← LexicalInit.endAssertion (← finish a k t) | none
  return ⟨k,a,d,if prior.isSome then .earlier else .self⟩

def checked (t : Tokens) : Option Tokens := do
  let (.getter,t) ← LexicalInit.functionBody t | none
  let t ← take [.word "f",.lp,.rp,.semi] (← LexicalInit.assertion t)
  LexicalInit.endAssertion t

def outside (a : Bool) (t : Tokens) : Option Program := do
  let (k,t) ← scope a t
  let check := checked t
  let (d,t) ← declaration a (check.getD t)
  let (u,t) ← nullish t
  guard (!(check.isSome && u))
  let [] ← finish a k t | none
  return ⟨k,a,d,if check.isSome then .captured else .simple u⟩

def asyncFunction (t : Tokens) : Option Tokens := do
  take [.word "function",.lp,.rp,.lc] (← start "async" t)

def asyncHead (t : Tokens) : Option Tokens := do
  asyncFunction (← take [.word "asyncTest",.lp] t)

def throwsAsync (t : Tokens) : Option Tokens := do
  asyncFunction (← take [.word "await",.word "assert",.dot,.word "throwsAsync",
    .lp,.word "ReferenceError",.comma] t)

theorem split_using (t : Tokens) : declaration false
    (⟨.word "using",false⟩ :: ⟨.word "x",true⟩ :: t) = none := rfl

end Read

def parse (t : Tokens) : Option Program :=
  match Read.asyncHead t with
  | some ts =>
    match Read.throwsAsync ts with
    | some us => Read.direct true us
    | none => Read.outside true ts
  | none =>
    match LexicalInit.assertion t with
    | some us => Read.direct false us
    | none => Read.outside false t
end JsProof.Test262.UsingScope

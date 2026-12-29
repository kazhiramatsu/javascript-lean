import Test262OptionalLex
import Test262ModuleCoordinationSyntax
import Test262ModuleSourceExport

/-!
An optional call starting at import.meta or at the Promise produced
by ImportCall. Parentheses around either expression preserve its value.
The optional token is lexed as a unit, with the decimal digit restriction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.ModuleChain

inductive Base where
  | metadata
  | promise (specifier : String)
  deriving Repr, DecidableEq

structure Attempt where
  base : Base
  grouped : Bool
  property : Bool
  deriving Repr, DecidableEq

namespace Read
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (take)
open ModuleCoordination.Read (specifier)

def base (ts : Tokens) : Option (Base × Tokens) := do
  let t ← take [.word "import"] ts
  if let some t := take [.dot,.word "meta"] t then return (.metadata,t)
  let (name,t) ← specifier (← take [.lp] t)
  return (.promise name,← take [.rp] t)

def expr (ts : Tokens) : Option (Attempt × Tokens) := do
  let paren := take [.lp] ts
  let (input,t) ← base (paren.getD ts)
  let t ← if paren.isSome then take [.rp] t else some t
  let t ← take [Optional.link] t
  let member := take [.word "p"] t
  return (⟨input,paren.isSome,member.isSome⟩,← take [.lp,.rp] (member.getD t))

def attempt (ts : Tokens) : Option (Attempt × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc,.word "void",.lp] ts
  let (call,t) ← expr t
  return (call,← take [.rp,.semi,.rc,.rp,.semi] t)

def calls : Nat → Tokens → Option (List Attempt)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,u) ← attempt t
    return c :: (← calls n u)

def parse (text : String) : Option (List Attempt) := do
  let .ok ts := Optional.lex text | none
  calls 64 ts

theorem parsed {text xs} (ok : parse text = some xs) :
    ∃ ts, Optional.lex text = .ok ts ∧ calls 64 ts = some xs := by
  unfold parse at ok
  split at ok
  · exact ⟨_,by assumption,ok⟩
  · contradiction

def empty (ts : Tokens) : Option Unit :=
  match ts with
  | [] => some ()
  | _ => none

end Read

def requests (xs : List Attempt) : List String :=
  xs.filterMap fun a => match a.base with
    | .metadata => none
    | .promise name => some name

end JsProof.Test262.ModuleChain

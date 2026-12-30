import Test262IntlDurationPatternPartsLex

/-!
The two interop comparisons pair a Temporal operand and a plain duration-like. Every constructor argument is an unsigned integral Number. Only one final diagnostic interpolation is admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTemporal
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)
abbrev Tokens := Runtime.Tokens
abbrev Fields := IntlDurationPattern.Fields

inductive Operand where
  | object (args : List Nat)
  | string (text : Text)
  deriving Repr, Lean.ToExpr

structure Row where
  operand : Operand
  fields : Fields
  deriving Repr, Lean.ToExpr

inductive Command where
  | compare (isText : Bool) (rows : List Row)
  | rewrite (args : List Nat)
  deriving Repr, Lean.ToExpr

structure Program where
  parts : Bool
  command : Command
  deriving Repr, Lean.ToExpr

def lexAll := IntlDurationPatternParts.lexWith
  [("#object","\"${object}\"`"),("#string","\"${string}\"`")]

namespace Read

def item (s : String) (index : Bool) (k : String) : List Lexeme :=
  [.word s] ++ (if index then [.lb,.word "i",.rb] else []) ++ [.dot,.word k]

def assertion (index : Bool) (k : String) : List Lexeme :=
  [.word "assert",.dot,.word "sameValue",.lp] ++ item "actual" index k ++
    [.comma] ++ item "expected" index k ++ [.rp,.semi]

def helper (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.word "assertSameParts",.lp,.word "actual",.comma,
    .word "expected",.rp,.lc] ts
  let ts ← take (assertion false "length") ts
  let ts ← take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",
    .word "#lt",.word "actual",.dot,.word "length",.semi,.increment,.word "i",.rp,.lc] ts
  let ts ← take (assertion true "type") ts
  let ts ← take (assertion true "value") ts
  let ts ← take (assertion true "unit") ts
  take [.rc,.rc] ts

def arguments : Nat → Reader (List Nat)
  | _,⟨.rp,_⟩::ts => some ([],ts)
  | n+1,⟨.number v,_⟩::ts => do
    match ts with
    | ⟨.rp,_⟩::ts => return ([v],ts)
    | ⟨.comma,_⟩::ts =>
      let (rest,t) ← arguments n ts
      return (v::rest,t)
    | _ => none
  | _,_ => none

def temporal (ts : Tokens) := do
  let ts ← take [.word "new",.word "Temporal",.dot,.word "Duration",.lp] ts
  arguments 10 ts

def operand : Bool → Reader Operand
  | true,⟨.str s,_⟩::ts => some (.string s,ts)
  | false,ts => do
    let (args,t) ← temporal ts
    return (.object args,t)
  | _,_ => none

def label (isText : Bool) := if isText then "string" else "object"

def rows (isText : Bool) : Nat → Reader (List Row)
  | _,⟨.rb,_⟩::ts => some ([],ts)
  | n+1,ts => do
    let t ← take [.lc,.word (label isText),.colon] ts
    let (x,t) ← operand isText t
    let t ← take [.comma,.word "durationLike",.colon,.lc] t
    let (xs,t) ← IntlDurationPattern.Read.fields 10 t
    let t ← take [.comma,.rc,.comma] t
    let (more,t) ← rows isText n t
    return (⟨x,xs⟩::more,t)
  | _,_ => none

end Read
end JsProof.Test262.IntlDurationTemporal

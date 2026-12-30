import Test262IntlNumeralLex
import ObjectIntlConstructorLocalesCases

/-!
The positive tables have one of two assertion shapes. Preserve the
difference between a direct tag, a dense array, and an ordinary object
without an inherited length. Read the expected values independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlConstructorLocales
open Values Objects


open Intl.ConstructorLocales
open Intl.Options (ascii)
open PromiseMethod (take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlNumeral.lexAll

structure Program where
  family : Family
  rows : List Row
  deriving Repr, Lean.ToExpr, DecidableEq

namespace Read
abbrev Words := List Runtime.Lexeme

def array : Tokens → Option (List Text × Tokens)
  | ⟨.lb,_⟩::⟨.rb,_⟩::ts => some ([],ts)
  | ⟨.lb,_⟩::⟨.str x,_⟩::⟨.rb,_⟩::ts => some ([x],ts)
  | ⟨.lb,_⟩::⟨.str x,_⟩::⟨.comma,_⟩::⟨.str y,_⟩::⟨.rb,_⟩::ts => some ([x,y],ts)
  | _ => none

def own (sized : Bool) (one : Bool) : Words :=
  let first := if !sized && one then 1 else 0
  let key : Runtime.Lexeme := if sized then .word "length" else .number (first+1)
  let value : Runtime.Lexeme := if sized then .number (if one then 1 else 0)
    else .str (ascii "fr")
  [.lc,.number first,.colon,.str (ascii (if sized then "DE" else "ja")),.comma,
    key,.colon,value,.rc]

def input (ts : Tokens) : Option (Intl.ConstructorLocales.Input × Tokens) :=
  match ts with
  | ⟨.word "undefined",_⟩::rest => some (.omitted,rest)
  | ⟨.str s,_⟩::rest => if s = ascii "EN" then some (.direct,rest) else none
  | ⟨.lb,_⟩::_ => do
    let (xs,t) ← array ts
    return (.array xs,t)
  | ⟨.lc,_⟩::_ =>
    if let some t := take (own true false) ts then some (.sized false,t)
    else if let some t := take (own true true) ts then some (.sized true,t)
    else if let some t := take (own false false) ts then some (.missing false,t)
    else if let some t := take (own false true) ts then some (.missing true,t)
    else none
  | _ => none

def expected (f : Family) (ts : Tokens) : Option (Option (List Text) × Tokens) :=
  match f,ts with
  | .segmenter,⟨.lb,_⟩::⟨.word "defaultLocale",_⟩::⟨.rb,_⟩::t => some (none,t)
  | .segmenter,_ => do
    let (xs,t) ← array ts
    return (some xs,t)
  | _,⟨.word "defaultLocale",_⟩::t => some (none,t)
  | _,⟨.str s,_⟩::t => some (some [s],t)
  | _,_ => none

def row (f : Family) (ts : Tokens) : Option (Row × Tokens) := do
  let (x,t) ← input (← take [.lb] ts)
  let (values,t) ← expected f (← take [.comma] t)
  let ⟨.comma,_⟩::⟨.str _,_⟩::⟨.rb,_⟩::⟨.comma,_⟩::t := t | none
  return (⟨x,values⟩,t)

def rows (f : Family) : Nat → Tokens → Option (List Row × Tokens)
  | 0,ts => do return ([],← take [.rb,.semi] ts)
  | n+1,ts => do
    let (head,t) ← row f ts
    let (tail,t) ← rows f n t
    return (head::tail,t)

def errors (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "errorTests",.eq,.lb,.lb,.lb,
    .str Bad.oed.tag,.rb,.comma] ts
  let ⟨.str _,_⟩::t := t | none
  let t ← take [.rb,.comma,.lb,.lb,.str Bad.privateUse.tag,.rb,.comma] t
  let ⟨.str _,_⟩::t := t | none
  take [.comma,.lb,.str (ascii "lookup"),.rb,.rb,.comma,.rb,.semi] t

end Read
end JsProof.Test262.IntlConstructorLocales

import ObjectIntlGroupingOptionsValue
import Test262IntlSignSyntax

/-!
Read the grouping wrapper, application order, arrays for for-of, diagnostics
and all return boundaries. A missing argument remains distinct from a
present undefined. The diagnostic strings have no side effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlGroupingOptions
open Values Objects


open Intl.GroupingOptions
open PromiseMethod (Reader take sameLine)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlSign.lexAll

structure Query where
  compact : Bool
  input : Input
  expected : Option Input
  deriving Repr, Lean.ToExpr, DecidableEq

abbrev Program := List Query

namespace Read
abbrev Words := IntlSign.Read.Words
abbrev literal := IntlSign.Read.literal

def value : Reader Input
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.word "true",_⟩::t => some (.flag true,t)
  | ⟨.word "false",_⟩::t => some (.flag false,t)
  | ⟨.str s,_⟩::t => some (.string s,t)
  | ⟨.number 0,_⟩::t => some (.zero,t)
  | ⟨.number 42,_⟩::t => some (.amount,t)
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.empty,t)
  | _ => none

def create : Words := [.word "new",.word "Intl",.dot,.word "NumberFormat",.lp,.word "undefined",.comma]
def access : Words := [.dot,.word "resolvedOptions",.lp,.rp,.dot,.word "useGrouping",.semi,.rc]
def same : Words := [.word "assert",.dot,.word "sameValue",.lp]

def field : Reader Input
  | ⟨.rc,_⟩::t => some (.omitted,t)
  | ts => do
    let (x,t) ← value (← take [.word "useGrouping",.colon] ts)
    return (x,← take [.rc] t)

def bag : Reader (Bool × Input)
  | ⟨.word "notation",_⟩::t => do
    let ts ← take [.colon,literal "compact"] t
    match ts with
    | ⟨.rc,_⟩::u => return ((true,.omitted),u)
    | ⟨.comma,_⟩::u =>
      let (x,v) ← field u
      return ((true,x),v)
    | _ => none
  | ts => do
    let (x,t) ← field ts
    return ((false,x),t)

def check (extended : Bool) : Reader Query := fun ts => do
  let t ← take same ts
  let ((compact,x),u) ← if extended then bag (← take [.word "render",.lp,.lc] t)
    else do
      let (v,w) ← value (← take [.word "resolveUseGrouping",.lp] t)
      pure ((false,v),w)
  let (answer,v) ← value (← take [.rp,.comma] u)
  let w ← if extended then do
      let (_,w) ← IntlSign.Read.text (← take [.comma] v)
      pure w
    else some v
  return (⟨compact,x,some answer⟩,← take [.rp,.semi] w)

def checks (extended : Bool) : Nat → Reader Program
  | 0,t => some ([],t)
  | n+1,ts => do
    let (x,t) ← check extended ts
    let (xs,w) ← checks extended n t
    return (x::xs,w)

def loop (name : String) (n : Nat) : Reader (List Input) := fun t => do
  let (xs,v) ← IntlNumeral.Read.rows value n
    (← take [.word "for",.lp,.word "let",.word name,.word "of",.lb] t)
  guard (xs.length = n)
  return (xs,← take [.rp,.lc] v)

def success (name : String) (expected : Runtime.Lexeme) : Words :=
  same ++ [.word "resolveUseGrouping",.lp,.word name,.rp,.comma,expected,.rp,.semi,.rc]

def extended (ts : Tokens) : Option Program := do
  let t ← take ([.word "function",.word "render",.lp,.word "options",.rp,.lc,
    .word "var",.word "nf",.eq] ++ create ++ [.word "options",.rp,.semi,.word "return"]) ts
  guard (sameLine t)
  let (xs,[]) ← checks true 18 (← take ([.word "nf"] ++ access) t) | none
  return xs

def ordinary (ts : Tokens) : Option Program := do
  let t ← take [.word "function",.word "resolveUseGrouping",.lp,.word "option",.rp,
    .lc,.word "return"] ts
  guard (sameLine t)
  let (xs,u) ← loop "string" 3 (← take (create ++
    [.lc,.word "useGrouping",.colon,.word "option",.rc,.rp] ++ access) t)
  let (middle,v) ← checks false 5 (← take (success "string" (.word "string")) u)
  let (ys,w) ← loop "falsy" 3 v
  let (zs,p) ← loop "invalidOptions" 9 (← take (success "falsy" (.word "false")) w)
  let q ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,
    .word "function",.lp,.rp,.lc,.word "return"] p
  guard (sameLine q)
  let [] ← take (create ++ [.lc,.word "useGrouping",.colon,.word "invalidOptions",.rc,.rp,
    .semi,.rc,.comma,literal "Throws RangeError when useGrouping value is not supported",.rp,.semi,.rc]) q | none
  return xs.map (fun x => ⟨false,x,some x⟩) ++ middle ++
    ys.map (fun x => ⟨false,x,some (.flag false)⟩) ++ zs.map (fun x => ⟨false,x,none⟩)

end Read

def parse (ts : Tokens) : Option Program := Read.extended ts <|> Read.ordinary ts
end JsProof.Test262.IntlGroupingOptions

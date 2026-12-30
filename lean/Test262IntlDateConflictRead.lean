import ObjectIntlDateConflictFields
import Test262IntlNumeralLex

/-!
Read literal order and row order separately. In the second loop each pair is destructured and used twice. Both template expressions have fixed substitutions. Strings and numbers are the only supplied option types.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateConflict
open Values Objects


open Intl.DateConflict
open Intl.Options (ascii)
open IntlNumeral.Read (Words rows text template)
open PromiseMethod (Reader take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlNumeral.lexAll

structure Program where
  computed : Bool
  calls : List Row
  deriving Repr, Lean.ToExpr

namespace Read
def q (s : String) := Runtime.Lexeme.str (ascii s)
def argument : Reader Input
  | ⟨.str s,_⟩::t => some (.string s,t)
  | ⟨.number n,_⟩::t => if n ≤ 3 then some (.number n,t) else none
  | _ => none

def prefixWords : Words := [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
  .word "function",.lp,.rp,.lc,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp]

def helper : Words :=
  [.word "function",.word "optionsThrow",.lp,.word "options",.comma,.word "testName",.rp,.lc] ++
  prefixWords ++ [.word "undefined",.comma,.word "options",.rp,.semi,.rc,.comma,
    .word "testName",.plus,q ":",.rp,.semi,.rc]

def entry : Reader Row := fun ts => do
  let ⟨.word a,_⟩::t ← take [.word "optionsThrow",.lp,.lc] ts | none
  let someStyle ← styles.find? (fun style => decide (style.name = a))
  let (v,t) ← text (← take [.colon] t)
  let ⟨.word b,_⟩::t ← take [.comma] t | none
  let component ← fields.find? (fun c => decide (c.name = b))
  let (x,t) ← argument (← take [.colon] t)
  let t ← take [.rc,.comma,q (a ++ "-" ++ b),.rp,.semi] t
  return (⟨component,x,someStyle,v⟩,t)

def sequence : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,u) ← entry t
    return x :: (← sequence n u)

def memberRow : Reader (Field × Input) := fun ts => do
  let (key,t) ← text (← take [.lb] ts)
  let k ← fields.find? (fun c => decide (ascii c.name = key))
  let (v,t) ← argument (← take [.comma] t)
  return ((k,v),← take [.rb] t)

def message (s : Style) := template
  ("new Intl.DateTimeFormat(\"en\", { ${option}: \"${value}\",  " ++ s.name ++
    ": \"short\" }) throws TypeError")

def attempt (s : Style) : Words :=
  prefixWords ++ [q "en",.comma,.lc,.lb,.word "option",.rb,.colon,.word "value",
    .comma,.word s.name,.colon,q "short",.rc,.rp,.semi,.rc,.comma,message s,.rp,.semi]

def computed (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "conflictingOptions",.eq,.lb] ts
  let (pairs,t) ← rows memberRow 40 t
  let t ← take [.semi,.word "for",.lp,.word "const",.lb,.word "option",.comma,.word "value",.rb,
    .word "of",.word "conflictingOptions",.rp,.lc] t
  let [] ← take (attempt .date ++ attempt .time ++ [.rc]) t | none
  return ⟨true,pairs.flatMap fun x => styles.map fun s => ⟨x.1,x.2,s,ascii "short"⟩⟩

def projected (ts : Tokens) : Option Program := do
  let calls ← sequence 64 (← take helper ts)
  return ⟨false,calls⟩
end Read

def parse (ts : Tokens) := Read.projected ts <|> Read.computed ts
end JsProof.Test262.IntlDateConflict

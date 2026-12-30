import Test262IntlUnboxRows
import Test262IntlDateFractionSyntax
import Test262TemporalLex

/-!
Consume complete receiver tables in order. A single template production admits exactly one String(value) substitution. A dedicated token represents the one positive decimal spelling before unary minus. Check the return line in both valueOf functions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlUnbox
open Values Objects


open Intl.Options (ascii)
open TemporalLex (take)
abbrev Tokens := TemporalLex.Tokens
abbrev Words := List Runtime.Lexeme
abbrev Program := Test

def template := "`" ++ String.ofList ((invalidPrefix .big).map Char.ofNat) ++ "${String(value)}.`"

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'`'::t => do
    let rest ← IntlDateFraction.consume (bytes template) ('`'::t)
    return ⟨.js (.word "#template"),line⟩::(← scan n false rest)
  | n+1,line,c::cs => do
    if let some rest := IntlDateFraction.consume (bytes "1234567.89") (c::cs) then
      return ⟨.js (.word "#fraction"),line⟩::(← scan n false rest)
    if let some (z,rest) := AsyncMeta.decimalBig c cs then
      return ⟨.big z,line⟩ :: (← scan n false rest)
    let (p,rest) ← Runtime.Lex.read false line c cs
    match p with
    | .space l => scan n l rest
    | .symbol k => return ⟨.js k,line⟩ :: (← scan n false rest)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported locale receiver token"

def hook (big : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.lc,.word "valueOf",.colon,.word "function",.lp,.rp,.lc,.word "return"] ts
  match big,t with
  | true,⟨.big 5,false⟩::t | false,⟨.js (.number 5),false⟩::t => take [.semi,.rc,.rc] t
  | _,_ => none

def readItem : Item → Tokens → Option Tokens
  | .undef => take [.word "undefined"]
  | .null => take [.word "null"]
  | .text => take [.str [53]]
  | .flag => take [.word "false"]
  | .symbol => take [.word "Symbol",.lp,.rp]
  | .five => take [.number 5]
  | .decimal => take [.minus,.word "#fraction"]
  | .nan => take [.word "NaN"]
  | .infinity => take [.minus,.word "Infinity"]
  | .object b => hook b

def list : List Item → Tokens → Option Tokens
  | [],t => some t
  | x::xs,t => do
    let t ← readItem x t
    if xs.isEmpty then return t
    list xs (← take [.comma] t)

def table (name : String) (t : Test) (xs : List Item) (ts : Tokens) : Option Tokens := do
  let t' ← list xs (← take [.word "var",.word name,.eq,.lb] ts)
  take (if t = .big then [.comma,.rb,.semi] else [.rb,.semi]) t'

def forEachHead (name : String) : Words :=
  [.word name,.dot,.word "forEach",.lp,.word "function",.lp,.word "value",.rp,.lc]

def begin (t : Test) : Words :=
  if t = .big then [.word "for",.lp,.word "const",.word "value",.word "of",.word "invalidValues",
    .rp,.lc] else forEachHead "invalidValues"

def owner : Test → String
  | .big => "BigInt" | .number => "Number" | .text => "String"

def call (t : Test) (value : Words) : Words :=
  [.word (owner t),.dot,.word "prototype",.dot,
    .word (if t = .text then "localeCompare" else "toLocaleString"),
    .dot,.word "call",.lp] ++ value ++ (if t = .text then [.comma,.str []] else []) ++ [.rp,.semi]

def bad (t : Test) : Words :=
  begin t ++ [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.word "function",
    .lp,.rp,.lc] ++ (if t = .big then [] else [.word "var",.word "result",.eq]) ++
    call t [.word "value"] ++ [.rc,.comma] ++
    (if t = .big then [.word "#template"] else
      [.str (invalidPrefix t),.plus,.word "value",.plus,.str [46]]) ++ [.rp,.semi,.rc] ++
    (if t = .big then [] else [.rp,.semi])

def good : Words := forEachHead "validValues" ++
  [.word "var",.word "Constructor",.eq,.word "Number",.semi,.word "var",.word "valueResult",.eq] ++
  call .number [.word "value"] ++ [.word "var",.word "objectResult",.eq] ++
  call .number [.word "new",.word "Constructor",.lp,.word "value",.rp] ++
  [.word "assert",.dot,.word "sameValue",.lp,.word "valueResult",.comma,.word "objectResult",
    .comma,.str validFirst,.plus,.word "value",.plus,.str validLast,.rp,.semi,.rc,.rp,.semi]

def read (t : Test) (ts : Tokens) : Option Program := do
  let rest ← table "invalidValues" t (invalid t) ts
  let rest ← if t = .number then table "validValues" t valid rest else some rest
  let rest ← take (bad t) rest
  let [] ← if t = .number then take good rest else some rest | none
  return t

def parse (ts : Tokens) := read .number ts <|> read .text ts <|> read .big ts
end JsProof.Test262.IntlUnbox

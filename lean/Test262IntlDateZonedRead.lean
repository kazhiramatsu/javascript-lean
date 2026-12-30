import Test262TemporalConstruct
import ObjectIntlOptions

/-!
Recognize a rest binding with an adjacent ellipsis and decimal BigInts with separators only between digits. Keep the invoked method in the syntax tree independently of the directory name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateZoned
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Options (ascii)
open TemporalLex (take arrow)

abbrev Tokens := TemporalLex.Tokens

def tail (x : Nat) : List Char → Option (Nat × List Char)
  | 'n'::cs => if cs.head?.any idPart then none else some (x,cs)
  | '_'::d::cs => if digit d then tail (x*10+(d.toNat-48)) cs else none
  | d::cs => if digit d then tail (x*10+(d.toNat-48)) cs else none
  | [] => none

def decimal (c : Char) (cs : List Char) : Option (Nat × List Char) := do
  guard (digit c)
  if c = '0' then AsyncMeta.decimalBig c cs else tail (c.toNat-48) cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'.'::'.'::'.'::cs => return ⟨.js (.word "#rest"),line⟩::(← scan n false cs)
  | n+1,line,c::cs => do
    if let some (v,t) := decimal c cs then
      return ⟨.big v,line⟩::(← scan n false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan n next t
    | .symbol token => return ⟨.js token,line⟩::(← scan n false t)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 4096 then reject "syntax" "large DateTimeFormat program" else
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported date token"
  | some t => .ok t

structure Program where
  startNs : Nat
  endNs : Option Nat
  parts : Bool
  deriving Repr, Lean.ToExpr

def method (range parts : Bool) :=
  (if range then "formatRange" else "format") ++ if parts then "ToParts" else ""

def create (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "const",.word name,.eq,.word "new",.word "Temporal",.dot,
    .word "ZonedDateTime",.lp] ts
  let ⟨.big n,_⟩::t := t | none
  return (n,← take [.comma,.word "timeZone",.rp,.semi] t)

def read (range parts : Bool) (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "formatter",.eq,.word "new",.word "Intl",.dot,
    .word "DateTimeFormat",.lp,.rp,.semi,.word "const",.lc,.word "timeZone",.comma,
    .word "#rest",.word "options",.rc,.eq,.word "formatter",.dot,.word "resolvedOptions",
    .lp,.rp,.semi] ts
  let name := if range then "datetime1" else "datetime"
  let (x,t) ← create name t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",.word name,
    .dot,.word "toLocaleString",.lp,.word "undefined",.comma,.word "options",.rp,.comma,
    .str (ascii "string"),.comma,.str (ascii "toLocaleString() with same options succeeds"),.rp,.semi] t
  let (y,t) ← if range then (create "datetime2" t).map (fun p => (some p.1,p.2)) else some (none,t)
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] t
  let m := method range parts
  let arg : List Lexeme := if range then [.comma,.word "datetime2"] else []
  let [] ← take ([.word "formatter",.dot,.word m,.lp,.word name] ++ arg ++
    [.rp,.comma,.str (ascii (m ++ "() does not support Temporal.ZonedDateTime")),.rp,.semi]) (← arrow t)
    | none
  return ⟨x,y,parts⟩

def parse (ts : Tokens) : Option Program :=
  read false false ts <|> read false true ts <|> read true false ts <|> read true true ts

end JsProof.Test262.IntlDateZoned

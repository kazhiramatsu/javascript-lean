import Test262TemporalConstruct
import Test262IntlNumeralLex
import ObjectIntlDatePlainFields

/-!
Five plain Temporal families, single or range. Templates are non-escaped fixed messages with known interpolations. Keep all date operands and the independent Date.UTC reference in the parsed program.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDatePlain
open Values (Text)
open Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Options (ascii)
open Intl.DatePlain (Shape)
open TemporalLex (word name string take arrow)

abbrev Tokens := TemporalLex.Tokens

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'`'::cs => do
    let (raw,t) ← IntlNumeral.Read.raw cs
    return ⟨.js (IntlNumeral.Read.template (String.ofList raw)),line⟩::(← scan n false t)
  | n+1,line,c::cs => do
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan n next t
    | .symbol token => return ⟨.js token,line⟩::(← scan n false t)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 4096 then reject "syntax" "large temporal zone style loop" else
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported temporal zone style token"
  | some t => .ok t

structure Program where
  shape : Shape
  locale : Text
  order : List Text
  left : List TemporalConstruct.Literal
  right : Option (List TemporalConstruct.Literal)
  reference : Option (List Nat)
  deriving Repr, Lean.ToExpr

def key : Shape → String
  | .date => "date"
  | .dateTime => "pdt"
  | .time => "time"
  | .monthDay => "md"
  | .yearMonth => "ym"

def select (id : String) : Option (Shape × Bool) := do
  let names := [Shape.date,.dateTime,.time,.monthDay,.yearMonth]
  if let some k := names.find? (fun k => decide (id = key k)) then return (k,false)
  return (← names.find? (fun k => decide (id = key k ++ "1")),true)

def labels : Nat → TemporalLex.Reader (List Text)
  | 0 => fun t => return ([],← take [.rb] t)
  | n+1 => fun t => do
    let (s,t) ← string t
    let (xs,t) ← labels n (← take (if n = 0 then [] else [.comma]) t)
    return (s::xs,t)

def calendarArgs : Nat → TemporalLex.Reader (List TemporalConstruct.Literal)
  | 0 => fun _ => none
  | n+1 => fun t => do
    let (a,t) ← match t with
      | ⟨.js (.number v),_⟩::tail => some (TemporalConstruct.Literal.integer v,tail)
      | ⟨.js (.str s),_⟩::tail => some (.text s,tail)
      | _ => none
    if let some tail := take [.rp,.semi] t then return ([a],tail)
    let (more,t) ← calendarArgs n (← take [.comma] t)
    return (a::more,t)

def temporal (s : Shape) (ts : Tokens) :=
  do calendarArgs 9 (← take [.eq,.word "new",.word "Temporal",.dot,.word s.family.name,.lp] ts)

def dateArgs : Nat → TemporalLex.Reader (List Nat)
  | 0 => fun _ => none
  | n+1 => fun t => do
    let ⟨.js (.number v),_⟩::tail := t | none
    if let some rest := take [.rp] tail then return ([v],rest)
    let (more,t) ← dateArgs n (← take [.comma] tail)
    return (v::more,t)

end JsProof.Test262.IntlDatePlain

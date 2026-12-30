import Test262IntlDateFractionSyntax
import ObjectIntlOptions
import ObjectIntlMathSingleTable

/-!
Fixed helper bodies, method and lexical binding positions. Exact pair literals remain data. An arrow must be on the same line as its parameter, a postfix update on the same line as i, and each return operand on the return line.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlMathSingle
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open IntlDateFraction (take arrow immediate)
open Intl.MathSingle (Row)
open Intl.Options (ascii)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
abbrev Words := List Lexeme

inductive Program where
  | defaults (parts : Bool)
  | table (parts : Bool) (xs : List Row)
  deriving Repr,Lean.ToExpr

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,l,'!'::'='::'='::t => do return ⟨.word "!==",l⟩ :: (← scan n false t)
  | n+1,l,'?'::t => do return ⟨.word "?",l⟩ :: (← scan n false t)
  | n+1,l,'<'::t => do return ⟨.word "<",l⟩ :: (← scan n false t)
  | n+1,l,c::cs => do
    let (x,t) ← Runtime.Lex.read false l c cs
    match x with
    | .space l => scan n l t
    | .symbol k => return ⟨k,l⟩ :: (← scan n false t)

def lexAll (body : String) : Result Tokens :=
  match scan (body.utf8ByteSize+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported NumberFormat coercion token"

def newNF (decl : String) : Words :=
  [.word decl,.word "nf",.eq,.word "new",.word "Intl",.dot,.word "NumberFormat",.lp,.rp,.semi]

def method (parts : Bool) := if parts then "formatToParts" else "format"
def format (parts : Bool) (x : Words) : Words :=
  [.word "nf",.dot,.word (method parts),.lp] ++ x ++ [.rp]

def checked (fn a b : Words) : Words := fn ++ [.lp] ++ a ++ [.comma] ++ b ++ [.rp,.semi]
def assertSame : Words := [.word "assert",.dot,.word "sameValue"]
def declare (x : String) (body : Words) := [.word "const",.word x,.eq] ++ body ++ [.semi]

def baseline := declare "resultNaN" (format false [.word "NaN"])

def defaults (ts : Tokens) : Option Program := do
  let t ← take (newNF "const" ++ baseline) ts
  let t ← take (checked assertSame (format false []) [.word "resultNaN"]) t
  let [] ← take (checked assertSame (format false [.word "undefined"]) [.word "resultNaN"]) t | none
  return .defaults false

def binding (s field : String) : Words := [.word s,.dot,.word field]
def projected (s field : String) : Words := [.word s,.lb,.word "i",.rb,.dot,.word field]
def testParts (right msg : String) : Words := [.word "assert",.lp,.word "partsEquals",.lp,
    .word "implicit",.comma,.word right,.rp,.comma,.str (ascii msg),.rp,.semi]

def neq (a b : Words) (ts : Tokens) : Option Tokens := do
  let t ← take ([.word "if",.lp] ++ a ++ [.word "!=="] ++ b ++ [.rp,.word "return"]) ts
  immediate [.word "false",.semi] t

def nanParts (ts : Tokens) : Option Program := do
  let t ← take (newNF "var" ++ declare "implicit" (format true []) ++
    declare "explicit" (format true [.word "undefined"]) ++ baseline) ts
  let t ← take (declare "result" [.lb,.lc,.word "type",.colon,.str (ascii "nan"),.comma,
    .word "value",.colon,.word "resultNaN",.rc,.rb]) t
  let t ← take (testParts "explicit"
    "formatToParts() should be equivalent to formatToParts(undefined)") t
  let t ← take (testParts "result"
    "Both implicit and explicit calls should have the correct result") t
  let t ← take [.word "function",.word "partsEquals",.lp,.word "parts1",.comma,.word "parts2",
    .rp,.lc] t
  let t ← neq (binding "parts1" "length") (binding "parts2" "length") t
  let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",
    .word "<",.word "parts1",.dot,.word "length",.semi,.word "i"] t
  let t ← immediate [.increment,.rp,.lc] t
  let t ← take [.word "var",.word "part1",.eq,.word "parts1",.lb,.word "i",.rb,.semi,
    .word "var",.word "part2",.eq,.word "parts2",.lb,.word "i",.rb,.semi] t
  let t ← neq (binding "part1" "type") (binding "part2" "type") t
  let t ← neq (binding "part1" "value") (binding "part2" "value") t
  let [] ← immediate [.word "true",.semi,.rc] (← take [.rc,.word "return"] t) | none
  return .defaults true

def literal : Reader Datum
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.word "true",_⟩::t => some (.flag true,t)
  | ⟨.word "false",_⟩::t => some (.flag false,t)
  | ⟨.str v,_⟩::t => some (.text v,t)
  | ⟨.word "NaN",_⟩::t => some (.number .nan,t)
  | ⟨.word "Infinity",_⟩::t => some (.number .posInfinity,t)
  | ⟨.minus,_⟩::⟨.word "Infinity",_⟩::t => some (.number .negInfinity,t)
  | ⟨.plus,_⟩::⟨.number 0,_⟩::t => some (.number (.ofNat 0),t)
  | ⟨.number n,_⟩::t =>
      if n ≤ 9007199254740991 then some (.number (.ofNat n),t) else none
  | _ => none

def pairs : Nat → Reader (List Row)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← literal (← take [.lb] t)
    let (y,t) ← literal (← take [.comma] t)
    let t ← take [.rb] t
    match t with
    | ⟨.rb,_⟩::rest => return ([(x,y)],rest)
    | ⟨.comma,_⟩::rest =>
      let (ys,tail) ← pairs n rest
      return ((x,y)::ys,tail)
    | _ => none

def helper (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "assertSameParts",.lp,.word "actual",.comma,.word "expected",
    .rp,.lc] ts
  let t ← take (checked assertSame (binding "actual" "length") (binding "expected" "length")) t
  let t ← take [.word "for",.lp,.word "let",.word "i",.eq,.number 0,.semi,.word "i",
    .word "<",.word "expected",.dot,.word "length",.semi,.increment,.word "i",.rp,.lc] t
  let t ← take (checked assertSame (projected "actual" "type") (projected "expected" "type")) t
  let t ← take (checked assertSame (projected "actual" "value") (projected "expected" "value")) t
  take [.rc,.rc] t

def compare (parts : Bool) (x y : String) :=
  checked (if parts then [.word "assertSameParts"] else assertSame)
    (format parts [.word x]) (format parts [.word y])

def suffix (parts : Bool) (ts : Tokens) : Option Tokens := do
  let t ← arrow (← take [.word "toNumberResults",.dot,.word "forEach",.lp,.word "pair"] ts)
  let t ← take [.lc,.word "const",.lb,.word "value",.comma,.word "result",.rb,
    .eq,.word "pair",.semi] t
  let t ← take (compare parts "value" "result" ++ [.rc,.rp,.semi]) t
  let t ← take [.word "let",.word "count",.eq,.number 0,.semi,.word "const",.word "dummy",.eq,
    .lc,.rc,.semi] t
  let t ← arrow (← take [.word "dummy",.lb,.word "Symbol",.dot,.word "toPrimitive",.rb,.eq,
    .word "hint"] t)
  let t ← take [.lp,.word "hint",.same,.str (ascii "number"),.word "?",.increment,.word "count",
    .colon,.word "NaN",.rp,.semi] t
  let t ← take (compare parts "dummy" "count") t
  let t ← take (checked assertSame [.word "count"] [.number 1]) t
  let t ← arrow (← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .lp,.rp] t)
  take (format parts [.word "Symbol",.lp,.rp] ++ [.comma,.str (ascii
    "ToNumber(arg) throws a TypeError when arg is of type 'Symbol'"),.rp,.semi]) t

def tableBody (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "toNumberResults",.eq,.lb] ts
  let (xs,t) ← pairs t.length t
  let t ← take (.semi :: newNF "const") t
  let (parts,t) ← match t with
    | ⟨.word "function",_⟩::_ => (helper t).map (fun tail => (true,tail))
    | _ => some (false,t)
  let [] ← suffix parts t | none
  return .table parts xs

def parse (ts : Tokens) := defaults ts <|> nanParts ts <|> tableBody ts
end JsProof.Test262.IntlMathSingle

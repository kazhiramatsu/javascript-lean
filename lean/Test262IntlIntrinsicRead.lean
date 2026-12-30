import ObjectIntlIntrinsicTarget
import Test262TemporalLex

/-!
Select the actual prototype method, receiver literal, helper write, guard, arguments and assertions together. The two decimal literals are distinct from member access. There is no filename-based inference.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIntrinsic
open Values Objects


open Intl.Intrinsic (Route)
open Intl.Options (ascii)
open TemporalLex (take)
abbrev Tokens := TemporalLex.Tokens
abbrev Words := List Runtime.Lexeme

structure Program where
  target : Route
  prototypeOption : Bool
  deriving Lean.ToExpr, Repr, DecidableEq

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'1'::'.'::'2'::'3'::'.'::tail => do
    return ⟨.js (.word "1.23"),line⟩ :: ⟨.js .dot,false⟩ :: (← scan n false tail)
  | n+1,line,c::cs => do
    if let some (z,rest) := AsyncMeta.decimalBig c cs then
      return ⟨.big z,line⟩ :: (← scan n false rest)
    let (p,rest) ← Runtime.Lex.read false line c cs
    match p with
    | .space l => scan n l rest
    | .symbol k => return ⟨.js k,line⟩ :: (← scan n false rest)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some t => .ok t
  | none => reject "syntax" "unsupported intrinsic locale call token"

def date (m : String) : Words :=
  [.word "new",.word "Date",.lp,.rp,.dot,.word m,.lp,.rp,.semi]
def compare (x : String) : Words :=
  [.str (ascii "a"),.dot,.word "localeCompare",.lp,.str (ascii x),.rp]
def assertion (same : Bool) : Words :=
  [.word "assert",.dot,.word (if same then "sameValue" else "notSameValue"),.lp]
def invoke (locale : String) : Words :=
  [.dot,.word "toLocaleString",.lp,.str (ascii locale),.rp]
def matchCtor (k : Route) : Words := [.word "if",.lp,.word "new",.word "Intl",.dot,
  .word k.service.name,.lp,.str (ascii "en"),.rp,.dot,.word "resolvedOptions",.lp,.rp,.dot,
  .word "locale",.same,.str (ascii "en"),.rp,.lc]
def assign (k : Route) : Words :=
  [.word "Object",.dot,.word "prototype",.dot,.word k.key,.eq] ++
  (match k with
  | .big => [.word "false"]
  | .number => [.number 1]
  | .date => [.str (ascii "2-digit")]
  | .text => [.str (ascii "base")]) ++ [.semi]

def taint (k : Route) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "taintDataProperty",.lp,.word "Intl",.comma,
    .str (ascii k.service.name),.rp,.semi] ts
  match k with
  | .big =>
    let ⟨.big 0,_⟩::t := t | none
    take [.dot,.word "toLocaleString",.lp,.rp,.semi] t
  | .number => take [.lp,.tenths 0 0,.rp,.dot,.word "toLocaleString",.lp,.rp,.semi] t
  | .date => take (date "toLocaleString" ++ date "toLocaleDateString" ++ date "toLocaleTimeString") t
  | .text => take (compare "b" ++ [.semi]) t

def option (k : Route) (ts : Tokens) : Option Tokens := do
  let t ← take ((if k.guarded then matchCtor k else []) ++ assign k ++
    assertion (k != .date)) ts
  match k with
  | .big =>
    let ⟨.big 12345,_⟩::t := t | none
    take (invoke "en-US" ++ [.comma,.str (ascii "12,345"),.rp,.semi]) t
  | .number =>
    take ([.word "1.23"] ++ invoke "en" ++ [.comma,.str (ascii "1.23"),.rp,.semi,.rc]) t
  | .date =>
    take ([.word "new",.word "Date",.lp,.rp] ++ invoke "en" ++
      [.dot,.word "length",.comma,.number 2,.rp,.semi,.rc]) t
  | .text => take (compare "A" ++ [.comma,.minus,.number 1,.rp,.semi,.rc]) t

def read (p : Bool) (k : Route) (ts : Tokens) : Option Program := do
  let [] ← (if p then option k ts else taint k ts) | none
  return ⟨k,p⟩

def parse (ts : Tokens) : Option Program :=
  let p := match ts with
  | ⟨.js (.word "taintDataProperty"),_⟩::_ => false
  | _ => true
  read p .big ts <|> read p .number ts <|> read p .date ts <|> read p .text ts
end JsProof.Test262.IntlIntrinsic

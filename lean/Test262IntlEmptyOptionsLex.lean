import Test262IntlNumeralLex
import ObjectIntlEmptyOptionsSyntax

/-!
Accept spread as a single punctuator. Keep line breaks across comments
for the restricted throw production and for automatic semicolon insertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlEmptyOptions
open Values Objects


open Intl.EmptyOptions
open Intl.Snapshot (Family)
abbrev Tokens := Runtime.Tokens

inductive Program where
  | compare (owner : Owner)
  | plural
  | poison (kind : Poison)
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Profile where
  | plain | year | plural
  deriving Repr, Lean.ToExpr, DecidableEq

def Program.profile : Program → Profile
  | .compare .dateTime => .year
  | .plural => .plural
  | _ => .plain

namespace Read
abbrev Words := List Runtime.Lexeme
def spread := Runtime.Lexeme.word "#spread"

def token (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '.', '.' :: '.' :: rest => some (.symbol spread,rest)
  | _,_ => IntlNumeral.Read.sourceToken line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,c::cs => do
    let (p,t) ← token line c cs
    return p.emit line (← scan n p.after t)
end Read

def lexAll (body : String) : Result Tokens :=
  match Read.scan (body.utf8ByteSize+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported empty-options token"

namespace Read
open PromiseMethod (take sameLine)
open Intl.Options (ascii)

def isLong : Poison → Bool
  | .fields .list | .fields .relative => false
  | _ => true

def decl (p : Poison) (k : String) (ts : Tokens) : Option Tokens := do
  let prop : Runtime.Lexeme := if p = .fields .relative then .word k else .str (ascii k)
  let getter : Words := if isLong p then [.str (ascii "get"),.colon,.word "function"]
    else [.word "get"]
  let t ← take ([prop,.colon,.lc] ++ getter ++ [.lp,.rp,.lc,.word "throw"]) ts
  guard (sameLine t)
  let kind := if p = .nested then "Test262Error" else "Error"
  let ⟨.str _,_⟩ :: t ← take [.word "new",.word kind,.lp] t | none
  take ([.rp,.semi,.rc] ++ (if isLong p then [.comma] else []) ++ [.rc,.comma]) t

def decls (p : Poison) : List String → Tokens → Option Tokens
  | [], t => some t
  | k::ks, t => do decls p ks (← decl p k t)

def setup (p : Poison) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "defineProperties",.lp,.word "Object",.dot,
    .word "prototype",.comma,.lc] ts
  let t ← take [.rc,.rp] (← decls p p.names t)
  match t with
  | ⟨.semi,_⟩ :: rest => some rest
  | ⟨.word "const",true⟩ :: _ => some t
  | _ => none
end Read
end JsProof.Test262.IntlEmptyOptions

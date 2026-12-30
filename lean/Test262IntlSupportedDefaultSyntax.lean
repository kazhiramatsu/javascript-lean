import Test262IntlSupportedListsSyntax

/-!
Track the explicit constructor call, result object, static call,
and duplicate test. The only new tokens are standalone comparison
operators. The special labels cannot be IdentifierNames.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedDefault
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open IntlSupportedLists.Read (helper invoke close size matcher each format)
open IntlConstruction.Read (assertion)
open PromiseMethod (take message)
abbrev Tokens := Runtime.Tokens

inductive Program where
  | duplicates (dirty : Bool)
  | tainted (names : List Text)
  | properties
  deriving Repr, Lean.ToExpr

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'>'::t => do return ⟨.word "#gt",line⟩::(← scan n false t)
  | n+1,line,'<'::t => do return ⟨.word "#lt",line⟩::(← scan n false t)
  | n+1,line,c::t => do
    let (part,rest) ← PromiseMethod.extra line c t
    return part.emit line (← scan n part.after rest)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 8192 then reject "syntax" "large locale request"
  else match scan (s.utf8ByteSize+1) false (bytes s) with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported locale token"

namespace Read
def locale : List Lexeme := [.word "var",.word "defaultLocale",.eq,.word "new",.word "Constructor",
  .lp,.rp,.dot,.word "resolvedOptions",.lp,.rp,.dot,.word "locale",.semi]
def two : List Lexeme := [.lb,.word "defaultLocale",.comma,.word "defaultLocale",.rb]
def bound := assertion ++ size "canonicalized" ++ [.word "#gt",.number 1,.comma,.word "false"]

def duplicate (dirty : Bool) (ts : Tokens) : Option Program := do
  let t ← take (locale ++ invoke "canonicalized" two ++ bound) ts
  let [] ← take close (← message t) | none
  return .duplicates dirty

def tainted (ts : Tokens) : Option Program := do
  let (names,t) ← IntlCanonical.Read.array ts
  let t ← take (each "matcher" ++ locale ++ invoke "canonicalized" (two ++ [.comma] ++ matcher)
    ++ bound) t
  let [] ← take (close ++ close) (← format t "matcher") | none
  return .tainted names
end Read
end JsProof.Test262.IntlSupportedDefault

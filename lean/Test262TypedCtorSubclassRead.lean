import Test262TypedCtorBackedRead

/-!
A single explicit derived constructor. The unreachable branch is
present twice, once in the constructor and once in the static getter.
Retain the two Boolean assignments and asserted object identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorSubclass
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedCtorBacked (Expected)
open TypedCtorBacked.Read (count expected)
open KeyedTable.Read (Reader take word text)
open TypedCallback.Read (same finish)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Program where
  before : Bool
  after : Bool
  bytes : Nat
  proto : Expected
  constructor : Expected
  deriving Repr, Lean.ToExpr

namespace Read

def variableName := "throwOnGrossBufferConstruction"

def assign : Reader Bool := fun t => do
  let (value,t) ← word (← take [.word variableName,.eq] t)
  let t ← take [.semi] t
  match value with
  | "true" => return (true,t)
  | "false" => return (false,t)
  | _ => none

def bomb (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.lc,.word "throw",.word "new",.word "Test262Error",.lp] t)
  take [.rp,.semi,.rc] t

def declaration (t : Tokens) : Option Tokens := do
  let t ← take [.word "class",.word "GrossBuffer",.word "extends",.word "ArrayBuffer",
    .lc,.word "constructor",.lp,.rp,.lc] t
  let t ← take [.word "super",.lp,.word "...",.word "arguments",.rp,.semi,
    .word "if",.lp,.word variableName,.rp] t
  let t ← take [.rc,.word "static",.word "get",.lb,.word "Symbol",.dot,
    .word "species",.rb,.lp,.rp] (← bomb t)
  take [.rc] (← bomb t)

def make (x ctor arg : String) :=
  take [.word "let",.word x,.eq,.word "new",.word ctor,.lp,.word arg,.rp,.semi]

def post (k : String) : Reader Expected := fun t => do
  let t ← take [.word "mysteryTA",.dot,.word "buffer",.dot,.word k,.comma] (← take same t)
  let (expected,t) ← expected t
  guard (decide (expected ≠ .shared))
  let t ← if k = "__proto__" then take [.dot,.word "prototype"] t else some t
  return (expected,← finish t)

end Read

def parse (t : Tokens) : Option Program := do
  let (pre,t) ← Read.assign (← take [.word "let"] t)
  let t ← take [.word "let",.word "grossBuf",.eq,.word "new",.word "GrossBuffer",.lp]
    (← Read.declaration t)
  let (n,t) ← count t
  let (post,t) ← Read.assign (← take [.rp,.semi] t)
  let t ← Read.make "grossTA" "Uint8Array" "grossBuf" t
  let t ← Read.make "mysteryTA" "Int8Array" "grossTA" t
  let (proto,t) ← Read.post "__proto__" t
  let (ctor,[]) ← Read.post "constructor" t | none
  return ⟨pre,post,n,proto,ctor⟩
end JsProof.Test262.TypedCtorSubclass

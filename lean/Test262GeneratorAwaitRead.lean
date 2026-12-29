import Test262KeyedScan
import Test262GeneratorAwaitFrame

/-!
Complete Script forms. The no-LineTerminator rule between async
and function is explicit, including block comments. A synchronous
nested function starts a new grammar context. Neither modules nor
an await as a bare reference in an async body are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorAwait
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Lex.Tokens
def lexAll := KeyedScan.lexAll

inductive Program where
  | call (arg expected : Nat)
  | nested (star : Bool) (value expected : Nat)
  | named (star : Bool)
  | reference (kind : Form) (value param body : Nat)
  | implicit (value : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read
open KeyedTable.Read (Reader take label)
def same := take [.word "assert",.dot,.word "sameValue",.lp]

def nat : Reader Nat
  | ⟨.decimal n,_,_⟩::t => do guard (n ≤ 999999); return (n,t)
  | _ => none

def expected (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← nat (← take [.comma] t)
  return (n,← take [.semi] (← label t))

def check (x : String) (t : Tokens) := do
  expected (← take [.word x] (← same t))

def star (t : Tokens) :=
  if let some u := take [.word "*"] t then (true,u) else (false,t)
def next (generator : Bool) (t : Tokens) : Option Tokens :=
  if generator then take [.dot,.word "next",.lp,.rp] t else some t

def call (t : Tokens) : Option Program := do
  let t ← take [.word "foo",.lp,.word "await",.rp,.lc,.word "return"] t
  let ⟨.word "await",_,false⟩::t := t | none
  let t ← take [.semi,.rc] t
  let (n,t) ← nat (← take [.word "foo",.lp] (← same t))
  let (v,[]) ← expected (← take [.rp] t) | none
  return .call n v

def nested (t : Tokens) : Option Program := do
  let ⟨.word "function",_,false⟩::t ← take [.word "async"] t | none
  let (gen,t) := star (← take [.word "foo",.lp,.rp,.lc,.word "function"] t)
  let (n,t) ← nat (← take [.word "bar",.lp,.rp,.lc,.word "await",.eq] t)
  let t ← next gen (← take [.semi,.rc,.word "bar",.lp,.rp] t)
  let t ← take [.semi,.rc,.word "foo",.lp,.rp,.semi] t
  let (v,[]) ← check "await" t | none
  return .nested gen n v

def block := take [.word "class",.word "C",.lc,.word "static",.lc]

def named (t : Tokens) : Option Program := do
  let (gen,t) := star (← take [.lp,.word "function"] t)
  let [] ← take [.word "await",.lp,.word "await",.rp,.lc,.rc,.rp,.semi,.rc,.rc] t | none
  return .named gen

def inner (t : Tokens) : Option (Form × Tokens) := do
  if let some u := take [.word "new",.lp,.word "class",.lc,.word "constructor"] t then
    return (.base,u)
  let (gen,t) := star (← take [.lp,.word "function"] t)
  return (.ofStar gen,t)

def reference (t : Tokens) : Option Program := do
  let (n,t) ← nat t
  let t ← take [.semi,.word "var",.word "fromParam",.comma,.word "fromBody",.semi] t
  let (kind,t) ← inner (← block t)
  let t ← take [.lp,.word "x",.eq,.word "fromParam",.eq,.word "await",.rp,.lc] t
  let t ← take [.word "fromBody",.eq,.word "await",.semi,.rc] t
  let t ← match kind with
    | .base => take [.rc,.rp] t
    | _ => next kind.star (← take [.rp,.lp,.rp] t)
  let (left,t) ← check "fromParam" (← take [.semi,.rc,.rc] t)
  let (right,[]) ← check "fromBody" t | none
  return .reference kind n left right

def implicit (t : Tokens) : Option Program := do
  let (n,t) ← nat (← take [.lc,.word "yield",.eq] t)
  let [] ← take [.semi,.rc,.word "catch",.lp,.word "_",.rp,.lc,.rc] t | none
  return .implicit n
end Read

def parse (t : Tokens) : Option Program := do
  if let some u := KeyedTable.Read.take [.word "function"] t then Read.call u
  else if let some u := KeyedTable.Read.take [.word "try"] t then Read.implicit u
  else if let some u := Read.block t then Read.named u
  else
    let t ← KeyedTable.Read.take [.word "var",.word "await"] t
    if let some u := KeyedTable.Read.take [.semi] t then Read.nested u
    else Read.reference (← KeyedTable.Read.take [.eq] t)
end JsProof.Test262.GeneratorAwait

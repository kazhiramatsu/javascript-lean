import Test262ArgumentsRules
import Test262CompoundLex
import ObjectDelete

/-!
One immediate or named simple function call. The target of the read
following delete must match the deletion target. Each assertion has a
Boolean result, and return is a restricted production.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteArgs
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArgumentScripts (Frame Link Refreshed)
open DescriptorScripts (bindName)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Target where
  | binding (x : String)
  | slot (i : Nat)
  | callee
  deriving Repr, Lean.ToExpr, DecidableEq

def Target.property : Target → Option Key
  | .binding _ => none
  | .slot i => some (Assign.indexKey i)
  | .callee => some ArgumentScripts.calleeKey

inductive Comparison where
  | same | different | strictEq
  deriving Repr, Lean.ToExpr

structure Program where
  call : ArgumentScripts.Program
  target : Target
  stored : Bool
  status : Bool
  cmp : Comparison
  expected : V
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word)
open ObjectBox.Read (assertionEnd literal)
open ProxyOrigin.Read (sameLine)

def ref (named : Bool) (t : Tokens) : Option (Target × Tokens) := do
  let (name,t) ← word t
  if name == "arguments" then
    if let some t := take [.dot,.word "callee"] t then return (.callee,t)
    if let some (⟨.number i,_⟩::t) := take [.lb] t then
      guard (i < 4294967295)
      return (.slot i,← take [.rb] t)
    return (.binding name,t)
  guard (named && (name == "a" || name == "b"))
  return (.binding name,t)

def result (t : Tokens) : Option (Bool × Tokens) := do
  let (name,t) ← word t
  match name with
  | "true" => return (true,t)
  | "false" => return (false,t)
  | _ => none

def store := take [.word "var",.word "d",.eq,.word "delete"]
def same := take [.word "assert",.dot,.word "sameValue",.lp]

def inlineCall (t : Tokens) : Option Program := do
  let t ← take [.lp,.word "function",.lp,.rp,.lc] t
  let (saved,target,t) ← if let some t := store t then do
    let (r,t) ← ref false t
    pure (true,r,← take [.word "d"] (← same (← take [.semi] t)))
  else do
    let (r,t) ← ref false (← take [.word "delete"] (← same t))
    pure (false,r,t)
  let (status,t) ← result (← take [.comma] t)
  let (method,t) ← word (← take [.word "assert",.dot] (← assertionEnd t))
  let cmp ← match method with
    | "sameValue" => some Comparison.same
    | "notSameValue" => some Comparison.different
    | _ => none
  let (second,t) ← ref false (← take [.lp] t)
  guard (decide (target = second))
  let (v,t) ← literal (← take [.comma] t)
  let [] ← take [.rc,.rp,.lp,.rp,.semi] (← assertionEnd t) | none
  let body := if saved then [DescriptorScripts.Statement.declare "d" none] else []
  return ⟨⟨[],[],body⟩,target,saved,status,cmp,v⟩

def named (t : Tokens) : Option Program := do
  let t ← take [.word "function",.word "foo",.lp,.word "a",.comma,.word "b",.rp,.lc] t
  let (target,t) ← ref true (← store t)
  let t ← take [.semi,.word "return"] t
  sameLine t
  let (status,t) ← result (← take [.word "d",.same] t)
  let (second,t) ← ref true (← take [.both] t)
  guard (decide (target = second))
  let (v,t) ← literal (← take [.same] t)
  let t ← take [.semi,.rc,.word "assert"] t
  let (method,t) := match take [.dot,.word "sameValue"] t with
    | some rest => (true,rest)
    | none => (false,t)
  let ⟨.number a,_⟩::t ← take [.lp,.word "foo",.lp] t | none
  let ⟨.number b,_⟩::t ← take [.comma] t | none
  let t ← take [.rp] t
  let t ← if method then take [.comma,.word "true"] t else some t
  let [] ← assertionEnd t | none
  let p : ArgumentScripts.Program := ⟨["a","b"],[.constant (.whole false a),
    .constant (.whole false b)],[.declare "d" none]⟩
  return ⟨p,target,true,status,.strictEq,v⟩
end Read

def parse (t : Tokens) := Read.inlineCall t <|> Read.named t
end JsProof.Test262.DeleteArgs

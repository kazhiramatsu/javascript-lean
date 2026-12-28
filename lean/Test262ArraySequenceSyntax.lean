import ObjectArrayPowersRun
import Test262ArrayOfRealm

/-!
Two counted loops and one harness probe. The parser keeps the
constructor form, all numeric arguments, both loop bounds and the
actual expected Boolean. Postfix ++ cannot cross a line break.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySequence
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorBuild.Id (root arrayProto arrayCtor)
open ArrayOf (initial globalId)
open Assign (lengthKey indexKey)
open CountedLoop (Declared Runs Finished Along value)
open TopLevel (Env)
open Arrays

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := ArrayOf.lexAll

inductive Program where
  | items (construct : Bool) (args : List Nat) (limit : Nat) (expected : Bool)
  | powers (stores checks : Nat)
  | constructor (expected : Bool)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .constructor _ => true
  | _ => false

namespace Read

def answer : Reader Bool := fun t => do
  let (b,t) ← word t
  guard (decide (b = "true" ∨ b = "false"))
  return (b == "true",← endAssertion t)

def natural : Reader Nat
  | ⟨.decimal n,_,_⟩::t => do guard (n ≤ 2^53); return (n,t)
  | _ => none

def items : Nat → Reader (List Nat)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← natural t
    if let some t := take [.rp] t then return ([x],t)
    let (xs,t) ← items n (← take [.comma] t)
    return (x::xs,t)

def step : Tokens → Option Tokens
  | ⟨.word "++",_,false⟩::t => take [.rp,.lc] t
  | _ => none

theorem no_split_increment (i : Nat) (t : Tokens) :
    step (⟨.word "++",i,true⟩::t) = none := rfl

def loop (declare : Bool) : Reader Nat := fun t => do
  let start := if declare then [.word "var"] else ([] : Parts)
  let t ← take ([.word "for",.lp] ++ start ++ [.word "i",.eq,.decimal 0,.semi,
    .word "i",.word "<"]) t
  let (n,t) ← natural t
  return (n,← step (← take [.semi,.word "i"] t))

def binding : Parts := [.word "var",.word "x",.eq]

def multiple (t : Tokens) : Option Program := do
  let t ← take binding t
  let ctor := take [.word "new"] t
  let (args,t) ← items 160 (← take [.word "Array",.lp] (ctor.getD t))
  let (n,t) ← loop true (← take [.semi] t)
  let t ← take [.word "var",.word "result",.eq,.word "true",.semi,.word "if",.lp,
    .word "x",.lb,.word "i",.rb,.word "!==",.word "i",.rp,.lc,
    .word "result",.eq,.word "false",.semi,.rc,.rc] t
  let (b,[]) ← answer (← take (same ++ [.word "result",.comma]) t) | none
  return .items ctor.isSome args n b

def initialK : Parts := [.word "k",.eq,.decimal 1,.semi]
def mul : Parts := [.word "k",.eq,.word "k",.word "*",.decimal 2,.semi]
def lookup : Parts := [.word "x",.lb,.word "k",.minus,.decimal 2,.rb]

def powers (t : Tokens) : Option Program := do
  let (n,t) ← loop true (← take (binding ++ [.lb,.rb,.semi,.word "var"] ++ initialK) t)
  let (m,t) ← loop false (← take (mul ++ lookup ++ [.eq,.word "k",.semi,.rc] ++ initialK) t)
  let t ← endAssertion (← take (mul ++ same ++ lookup ++ [.comma,.word "k"]) t)
  let [] ← take [.rc] t | none
  return .powers n m

def helper (t : Tokens) : Option Program := do
  let (v,t) ← answer (← take (same ++ [.word "isConstructor",.lp,.word "Array",.rp,.comma]) t)
  let [] ← take [.word "new",.word "Array",.lp,.rp,.semi] t | none
  return .constructor v

end Read

def parse (t : Tokens) := Read.multiple t <|> Read.powers t <|> Read.helper t
end JsProof.Test262.ArraySequence

import Test262FunctionNameEditsRun
import Test262FunctionAliasChunk

/-! Literal matched helper declarations. Body spelling is checked in addition to decoded strings, so an escaped use-strict lookalike cannot enable strict semantics. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameEdits
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (parent infoName)

open JsProof.Test262.Runtime (Tokens Lexeme)

def plain (s : String) := (bytes s).all fun c => decide (c.toNat ≠ 92)

def lexAll (s : String) : JsProof.Result Tokens :=
  if plain s then FunctionAlias.lex s else JsProof.reject "functionNameEdits" "unexpected escape"

theorem lexed {s ts} (spelling : plain s = true) (ok : FunctionAlias.lex s = .ok ts) :
    lexAll s = .ok ts := by rw [lexAll,ite_eq_left spelling,ok]



def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none


def checkPrefix := [Lexeme.word "assert",.dot,.word "sameValue",.lp]
def invocation := [Lexeme.word "f",.dot,.word "name"]
def close := [Lexeme.rp,.semi]

def stringArg : Tokens → Option (Text × Tokens)
  | ⟨.str s,_⟩::t => some (s,t)
  | _ => none

def wanted : Tokens → Option (Wanted × Tokens)
  | ⟨.word "name",_⟩::t => some (.captured,t)
  | ⟨.str s,_⟩::t => some (.literal s,t)
  | _ => none

def boolean : Tokens → Option (Bool × Tokens)
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def observes (ts : Tokens) : Option (Wanted × Tokens) := do
  let (v,t) ← wanted (← take (checkPrefix ++ invocation ++ [.comma]) ts)
  return (v,← take close t)

def flagTest (actual : List Lexeme) (ts : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← boolean (← take (checkPrefix ++ actual ++ [.comma]) ts)
  return (b,← take close t)

def replacement (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "f",.comma,
      .str (ascii "name"),.comma,.lc,.word "value",.colon] ts
  let (x,t) ← stringArg t
  return (x,← take [.rc,.rp,.semi] t)

def attemptSyntax (strict : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let beginTry := if strict then [Lexeme.word "assert",.dot,.word "throws",.lp,
    .word "TypeError",.comma,.word "function",.lp,.rp,.lc] else []
  let endTry := if strict then [Lexeme.rc,.rp,.semi] else []
  let (v,t) ← stringArg (← take (beginTry ++ invocation ++ [.eq]) ts)
  return (v,← take (.semi::endTry) t)

def helperName (strict : Bool) :=
  if strict then "testFunctionNameStrict" else "testFunctionName"

def helper (strict : Bool) (ts : Tokens) : Option (Helper × Tokens) := do
  let directive := if strict then [Lexeme.str (ascii "use strict"),.semi] else []
  let t ← take ([.word "function",.word (helperName strict),.lp,.word "f",.rp,.lc] ++
    directive ++ [.word "var",.word "name",.eq] ++ invocation ++ [.semi]) ts
  let (first,t) ← attemptSyntax strict t
  let (seen,t) ← observes t
  let (deleted,t) ← flagTest (.word "delete"::invocation) t
  let (inherited,t) ← observes t
  let (own,t) ← flagTest [.word "f",.dot,.word "hasOwnProperty",.lp,.str (ascii "name"),.rp] t
  let (second,t) ← attemptSyntax strict t
  let (readback,t) ← observes t
  let (v,t) ← replacement t
  let (result,t) ← observes t
  return (⟨first,seen,deleted,inherited,own,second,readback,v,result⟩,← take [.rc] t)

end JsProof.Test262.FunctionNameEdits

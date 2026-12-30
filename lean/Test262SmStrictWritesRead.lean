import Test262SmStrictWritesEval
import ObjectUpdateProperty

/-!
Parse all ordered literal fields and partial descriptor values. Hoisted declarations must be distinct, may appear between tests and are never used as the local binding. String wrappers require an actual construct call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictWrites
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Model Verified)
open Objects.Update (Operation)

structure Table where
  a : Nat
  w : Nat
  c : Nat
  b : Nat
  writable : Bool
  configurable : Bool
  lastW : Bool
  lastC : Bool
  deriving Repr,Lean.ToExpr

inductive Factory where
  | ordinary (t : Table)
  | array (t : Table)
  | string (s : Text)
  deriving Repr, Lean.ToExpr

def Factory.localName : Factory → String
  | .ordinary _ => "o"
  | .array _ => "a"
  | .string _ => "s"

abbrev Env := List (String × Factory)
def lookup (x : String) : Env → Option Factory
  | [] => none
  | (k,v)::tail => if k == x then some v else lookup x tail

structure Program where
  env : Env
  rows : List Row
  deriving Repr, Lean.ToExpr

abbrev lex := SmGeneratorSyntax.lex
abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme

def field (name : String) (t : Tokens) : Option (Bool × Tokens) := do
  booleanToken (← take [.word name,.colon] t)

def closing (t : Tokens) : Option Tokens := finish =<< take [.rc,.rp] t

def define (k : String) (t : Tokens) : Option Tokens := do
  take [.word "Object",.dot,.word "defineProperty",.lp,.word "o",.comma,
    .str (ascii k),.comma,.lc] t

def objectFactory (t : Tokens) : Option (Factory × Tokens) := do
  let (a,t) ← numberToken (← take [.word "var",.word "o",.eq,.lc,.word "all",.colon] t)
  let (w,t) ← numberToken (← take [.comma,.word "nowrite",.colon] t)
  let (c,t) ← numberToken (← take [.comma,.word "noconfig",.colon] t)
  let (b,t) ← numberToken (← take [.comma,.word "noble",.colon] t)
  let (wr,t) ← field "writable" (← define "nowrite" (← take [.rc,.semi] t))
  let (cfg,t) ← field "configurable" (← define "noconfig" (← closing t))
  let (lastW,t) ← field "writable" (← define "noble" (← closing t))
  let (lastC,t) ← field "configurable" (← take [.comma] t)
  let t ← tight (← take [.word "return"] (← closing t))
  let t ← finish (← take [.word "o"] t)
  pure (.ordinary ⟨a,w,c,b,wr,cfg,lastW,lastC⟩,← take [.rc] t)

def enter (t : Tokens) : Option Tokens := do tight (← take [.word "return"] t)

def arrayFactory (t : Tokens) : Option (Factory × Tokens) := do
  let t ← take [.word "Object",.dot,.word "defineProperties",.lp,.lb] (← enter t)
  let (a,t) ← numberToken t
  let (w,t) ← numberToken (← take [.comma] t)
  let (c,t) ← numberToken (← take [.comma] t)
  let (b,t) ← numberToken (← take [.comma] t)
  let (wr,t) ← field "writable" (← take [.rb,.comma,.lc,.number 1,.colon,.lc] t)
  let (cfg,t) ← field "configurable" (← take [.rc,.comma,.number 2,.colon,.lc] t)
  let (lastW,t) ← field "writable" (← take [.rc,.comma,.number 3,.colon,.lc] t)
  let (lastC,t) ← field "configurable" (← take [.comma] t)
  let t ← closing (← take [.rc] t)
  pure (.array ⟨a,w,c,b,wr,cfg,lastW,lastC⟩,← take [.rc] t)

def stringFactory (t : Tokens) : Option (Factory × Tokens) := do
  let (s,t) ← textToken (← take [.word "new",.word "String",.lp] (← enter t))
  pure (.string s,← take [.rc] (← finish (← take [.rp] t)))

def factory : String → Tokens → Option (Factory × Tokens)
  | "setup" | "obj" => objectFactory
  | "arr" => arrayFactory
  | "str" => stringFactory
  | _ => fun _ => none

def scriptRows : Nat → Env → Tokens → Option Program
  | 0,_,_ => none
  | _+1,e,[] => some ⟨e,[]⟩
  | n+1,e,⟨.word "function",_⟩::⟨.word name,_⟩::t => do
    guard (lookup name e).isNone
    let (f,t) ← factory name (← take [.lp,.rp,.lc] t)
    scriptRows n ((name,f)::e) t
  | n+1,e,t => do
    let (r,t) ← SmStrictBehavior.row t
    let p ← scriptRows n e t
    pure {p with rows:=r::p.rows}

def parse (ts : Tokens) := scriptRows (ts.length+1) [] ts

end JsProof.Test262.SmStrictWrites

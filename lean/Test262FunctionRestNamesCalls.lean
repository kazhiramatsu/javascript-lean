import Test262FunctionRestNamesTemplate

/-! An assertion must call the corresponding visible binding. Restrict binding sites so the distinct names cannot shadow assert or eval. Numbers are exact safe integers in this lexical domain. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionRestNames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Negative
open Negative.Bindings (Parameter Definition)
open GeneratorMeta (unpack)
open JsProof.Test262.Runtime (Lexeme Tokens)

inductive Body where
  | arrow (n : Name) (rhs : Nat)
  | ordinary (n : Name)

def declaration (binding : String) (k : Form) (ts : Tokens) : Option (Body × Tokens) := do
  match k with
  | .arrow =>
    let (n,t) ← identifier (← take [.word "var",.word binding,.eq,.lp,.word "..."] ts)
    let t ← tight (← take [.rp] t)
    let ⟨.number rhs,_⟩::t ← take [.arrow,.word n.text,.plus] t | none
    return (.arrow n rhs,← take [.semi] t)
  | .ordinary =>
    let (n,t) ← identifier (← take [.word "function",.word binding,.lp,.word "x",.comma,.word "..."] ts)
    let t ← tight (← take [.rp,.lc,.word "return"] t)
    return (.ordinary n,← take [.word n.text,.plus,.word "x",.semi,.rc] t)

def runtime (b : Body) (args : List Nat) (want : Text) : Option Case :=
  match b,args with
  | .arrow n rhs,xs => some ⟨.arrow,n,rhs,xs,want⟩
  | .ordinary n,a::xs => some ⟨.ordinary,n,a,xs,want⟩
  | _,_ => none

def probes (name : String) (b : Body) : Nat → Tokens → Option (List Case × Tokens)
  | n+1,⟨.word "assert",_⟩::ts => do
    let (xs,t) ← argumentsOf (← take [.dot,.word "sameValue",.lp,.word name,.lp] ts)
    let ⟨.str v,_⟩::t ← take [.comma] t | none
    let c ← runtime b xs v
    let (cs,t) ← probes name b n (← take [.rp,.semi] t)
    return (c::cs,t)
  | _,ts => some ([],ts)

end JsProof.Test262.FunctionRestNames

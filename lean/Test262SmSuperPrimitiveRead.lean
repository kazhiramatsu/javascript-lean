import Test262SmSuperHomeRealm
import Test262SymbolPool

/-!
Read every construction and explicit call argument independently. The two groups must exercise all six primitive kinds in order, with no hidden trailing statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperPrimitive
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration

open SmSuperDelete (same endCheck method)
abbrev lex := SmSuperSpread.lex

inductive Input where
  | number (n : Nat)
  | text (s : Text)
  | boolean (b : Bool)
  | symbol
  | null
  | undef
  deriving Lean.ToExpr

structure Probe where
  computed : Bool
  recv : Input
  expected : Input
  deriving Lean.ToExpr

structure Program where
  parent : String
  child : String
  description : Text
  checks : List Probe
  deriving Lean.ToExpr

def input (ts : Tokens) : Option (Input × Tokens) := do
  match ts with
  | ⟨.number _,_⟩::_ => do
    let (n,t) ← SmSuperSpread.number ts
    pure (.number n,t)
  | ⟨.str s,_⟩::t => pure (.text s,t)
  | ⟨.word "true",_⟩::t => pure (.boolean true,t)
  | ⟨.word "false",_⟩::t => pure (.boolean false,t)
  | ⟨.word "barsym",_⟩::t => pure (.symbol,t)
  | ⟨.word "null",_⟩::t => pure (.null,t)
  | ⟨.word "undefined",_⟩::t => pure (.undef,t)
  | _ => none

def name (computed : Bool) := if computed then "super_elem" else "super_prop"

def readOne (c : String) (computed : Bool) (t : Tokens) : Option (Probe × Tokens) := do
  let t ← take [.word "new",.word c,.lp,.rp,.dot,.word (name computed),.dot,.word "call",.lp]
    (← same t)
  let (x,t) ← input t
  let (y,t) ← input (← take [.rp,.comma] t)
  pure (⟨computed,x,y⟩,← endCheck t)

def readSix (c : String) (computed : Bool) (t : Tokens) : Option (List Probe × Tokens) := do
  let (a,t) ← readOne c computed t
  let (b,t) ← readOne c computed t
  let (d,t) ← readOne c computed t
  let (e,t) ← readOne c computed t
  let (f,t) ← readOne c computed t
  let (g,t) ← readOne c computed t
  let .number _ := a.recv | none
  let .text _ := b.recv | none
  let .boolean _ := d.recv | none
  let .symbol := e.recv | none
  let .null := f.recv | none
  let .undef := g.recv | none
  pure ([a,b,d,e,f,g],t)

def ret (t : Tokens) := do tight (← take [.word "return"] t)
def validName (s : String) := !(["g_prop_this","barsym","undefined","Symbol","assert"].contains s)

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← SmSuperSpread.cls (← take [.word "class"] ts)
  guard (validName a)
  let t ← take [.lc,.word "get",.word "prop_this",.lp,.rp,.lc] t
  let t ← finish (← take [.word "this"] (← ret t))
  let t ← finish (← take [.rc,.rc,.word "var",.word "g_prop_this",.eq,.str (ascii "prop_this")] t)
  let (b,t) ← SmSuperSpread.cls (← take [.word "class"] t)
  guard (validName b && a != b)
  let t ← method (name false) (← take [.word "extends",.word a,.lc] t)
  let t ← finish (← take [.word "super",.dot,.word "prop_this"] (← ret t))
  let t ← method (name true) (← take [.rc] t)
  let t ← finish (← take [.word "super",.lb,.word "g_prop_this",.rb] (← ret t))
  let (s,t) ← textToken (← take [.rc,.rc,.word "var",.word "barsym",.eq,.word "Symbol",.lp] t)
  let (xs,t) ← readSix b false (← finish (← take [.rp] t))
  let (ys,[]) ← readSix b true t | none
  pure ⟨a,b,s,xs ++ ys⟩

end JsProof.Test262.SmSuperPrimitive

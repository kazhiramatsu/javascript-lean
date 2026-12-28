import Test262ComputedAccessFlow
import Test262ComputedOrder
import ObjectExoticPrimitive

/-!
Two key objects, each with an explicitly read conversion function. One variant checks postfix increments immediately. The other pushes the pre-increment count into a named log and later compares both dense singleton arrays.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedCoerce
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Classes.WithComputed (Prim)
open ComputedOrder (Site Frame ValueDef Probe)
open ComputedAccess (fold Steps fold_iff)
open JsProof.Test262.Runtime (Tokens Lexeme)

def lex := ComputedAccess.lex

inductive Recording where
  | immediate (old : Nat)
  | push (second : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Hook where
  numeric : Bool
  record : Recording
  result : Prim
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Name where
  | plain (s : Text)
  | computed (second : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Entry where
  name : Name
  value : ValueDef
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  first : Hook
  second : Hook
  logs : Option (Nat × Nat)
  entries : List Entry
  total : Nat
  observations : List Probe
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.site (p : Program) := if p.logs.isSome then Site.instance else Site.literal

namespace Read
open ComputedAccess.Read (take text number word noLine same finish)

def logName (numeric second : Bool) : String :=
  if numeric then (if second then "key2vof" else "key1vof")
  else (if second then "key2ToString" else "key1ToString")

def logs (t : Tokens) : Option (Option Bool × Tokens) := do
  let t ← take [.word "var",.word "counter",.eq,.number 0,.semi] t
  match t with
  | ⟨.word "var",_⟩::⟨.word "key1",_⟩::_ => pure (none,t)
  | _ =>
    let (first,t) ← word (← take [.word "var"] t)
    let numeric := decide (first = logName true false)
    guard (first = logName numeric false)
    let t ← take [.eq,.lb,.rb,.semi,.word "var",.word (logName numeric true),
      .eq,.lb,.rb,.semi] t
    pure (some numeric,t)

def recording (logs : Option Bool) (t : Tokens) : Option (Recording × Tokens) := do
  match logs with
  | none =>
    let t ← same t
    let ⟨.word "counter",_⟩::⟨.increment,false⟩::t := t | none
    let (v,t) ← number (← take [.comma] t)
    pure (.immediate v,← finish t)
  | some numeric =>
    let (id,t) ← word t
    let second := decide (id = logName numeric true)
    guard (id = logName numeric second)
    let t ← take [.dot,.word "push",.lp,.word "counter",.rp,.semi,
      .word "counter",.addEq,.number 1,.semi] t
    pure (.push second,t)

def hook (logs : Option Bool) (second : Bool) (ts : Tokens) : Option (Hook × Tokens) := do
  let t ← take [.word "var",.word (if second then "key2" else "key1"),.eq,.lc] ts
  let (label,t) ← word t
  let numeric := decide (label = "valueOf")
  guard (numeric || label = "toString")
  let t ← take [.colon,.word "function",.lp,.rp,.lc] t
  let (action,t) ← recording logs t
  let t ← take [.word "return"] t
  guard (noLine t)
  if numeric then
    let (n,t) ← number t
    guard (n ≤ Classes.WithComputed.limit)
    let t ← take [.semi,.rc,.comma,.word "toString",.colon,.word "null",.rc,.semi] t
    pure (⟨true,action,.natural n⟩,t)
  else
    let (s,t) ← text t
    pure (⟨false,action,.text s⟩,← take [.semi,.rc,.rc,.semi] t)

def name : Tokens → Option (Name × Tokens)
  | ⟨.lb,_⟩::⟨.word "key1",_⟩::⟨.rb,_⟩::t => some (.computed false,t)
  | ⟨.lb,_⟩::⟨.word "key2",_⟩::⟨.rb,_⟩::t => some (.computed true,t)
  | ⟨.word x,_⟩::t => some (.plain ((bytes x).map Char.toNat),t)
  | _ => none

def body (cls : Bool) : Tokens → Option (ValueDef × Tokens)
  | ⟨.colon,_⟩::t => do
    guard (!cls)
    let (s,t) ← text t
    pure (.data s,t)
  | ts => do
    let t ← take [.lp,.rp,.lc,.word "return"] ts
    guard (noLine t)
    let (s,t) ← text t
    pure (.method s,← take [.semi,.rc] t)

def entries (cls : Bool) : Nat → Tokens → Option (List Entry × Tokens)
  | _,⟨.rc,_⟩::t => do
    let t ← if cls then some t else take [.semi] t
    pure ([],t)
  | 0,_ => none
  | n+1,t => do
    let (key,t) ← name t
    let (v,t) ← body cls t
    let t ← if cls then some t else take [.comma] t
    let (xs,t) ← entries cls n t
    pure (⟨key,v⟩::xs,t)

end Read

end JsProof.Test262.ComputedCoerce

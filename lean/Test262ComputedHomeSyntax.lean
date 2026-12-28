import Test262ComputedAccessFlow
import Test262ComputedOrderRead
import ObjectSuperReference
import ObjectPrototype
import Test262Source

/-!
The declaration order, home object, subsequent prototype change, computed names and complete assertion operands are independently parsed. Only primitive string names and exact integer operands contribute to super calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedHome
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Objects.Properties (Fields)
open ComputedOrder (Atom)
open ComputedAccess (fold Steps fold_iff)

abbrev Tokens := ComputedOrder.Tokens
def lex := ComputedOrder.lex

inductive Parent where
  | constant (suffix : Text)
  | update (separator : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Form where
  | method | getter | setter
  deriving Repr, DecidableEq, Lean.ToExpr

structure Entry where
  form : Form
  name : ComputedOrder.Expr
  first : Text
  deriving Repr, DecidableEq, Lean.ToExpr

structure Probe where
  name : Atom
  invoke : Bool
  rhs : Option Nat
  expected : Text
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  parent : Parent
  entries : List Entry
  probes : List Probe
  deriving Repr, DecidableEq, Lean.ToExpr

def Parent.mutates : Parent → Bool
  | .update _ => true
  | _ => false

namespace Read
open ComputedOrder.Read (take text number name sameLine plain)

def parent (t : Tokens) : Option (Parent × Tokens) := do
  let (env,t) ← ComputedOrder.Read.prelude t
  guard (env.identity && !env.symbols)
  match t with
  | ⟨.word "var",_⟩::⟨.word "value",_⟩::t =>
    let t ← take [.semi,.word "var",.word "proto",.assign,.lc,.word "m",.lp,
      .word "name",.comma,.word "v",.rp,.lc,.word "value",.assign,.word "name",.binary .add] t
    let (sep,t) ← text t
    pure (.update sep,← take [.binary .add,.word "v",.semi,.rc,.rc,.semi] t)
  | _ =>
    let t ← take [.word "var",.word "proto",.assign,.lc,.word "m",.lp,.rp,.lc,.word "return"] t
    guard (sameLine t)
    let (s,t) ← text t
    pure (.constant s,← take [.semi,.rc,.rc,.semi] t)

def entry (mutates : Bool) (t : Tokens) : Option (Entry × Tokens) := do
  let (form,t) ← match t with
    | ⟨.word "get",_⟩::t => some (Form.getter,t)
    | ⟨.word "set",_⟩::t => some (Form.setter,t)
    | _ => some (Form.method,t)
  guard (mutates = decide (form = .setter))
  let (x,t) ← name t
  if mutates then
    let t ← take [.lp,.word "v",.rp,.lc,.word "super",.dot,.word "m",.lp] t
    let (s,t) ← text t
    pure (⟨form,x,s⟩,← take [.comma,.word "v",.rp,.semi,.rc] t)
  else
    let t ← take [.lp,.rp,.lc,.word "return"] t
    guard (sameLine t)
    let (s,t) ← text t
    pure (⟨form,x,s⟩,← take [.binary .add,.word "super",.dot,.word "m",.lp,.rp,.semi,.rc] t)

def entries (mutates : Bool) : Nat → Tokens → Option (List Entry × Tokens)
  | _,⟨.rc,_⟩::t => do pure ([],← take [.semi] t)
  | 0,_ => none
  | n+1,t => do
    let (e,t) ← entry mutates t
    let (es,t) ← entries mutates n (← take [.comma] t)
    pure (e::es,t)

def refer (ts : Tokens) : Option (Atom × Tokens) := do
  let t ← take [.word "object"] ts
  match t with
  | ⟨.dot,_⟩::t => plain t
  | ⟨.lb,_⟩::t =>
    let (x,t) ← ComputedOrder.Read.atom t
    pure (x,← take [.rb] t)
  | _ => none

def assertion (ts : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] ts

def probe (mutates : Bool) (ts : Tokens) : Option (Probe × Tokens) := do
  let (x,invoke,rhs,t) ← if mutates then do
    let (x,t) ← refer ts
    let (v,t) ← number (← take [.assign] t)
    let t ← assertion (← take [.semi] t)
    pure (x,false,some v,← take [.word "value"] t)
  else do
    let (x,t) ← refer (← assertion ts)
    match t with
    | ⟨.lp,_⟩::⟨.rp,_⟩::t => pure (x,true,none,t)
    | _ => pure (x,false,none,t)
  let (v,t) ← text (← take [.comma] t)
  let (_,t) ← text (← take [.comma] t)
  pure (⟨x,invoke,rhs,v⟩,← take [.rp,.semi] t)

def probes (mutates : Bool) : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (a,t) ← probe mutates t
    pure (a::(← probes mutates n t))

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← Read.parent ts
  let t ← ComputedOrder.Read.take [.word "var",.word "object",.assign,.lc] t
  let (es,t) ← Read.entries p.mutates t.length t
  guard (!es.isEmpty)
  let t ← ComputedOrder.Read.take [.word "Object",.dot,.word "setPrototypeOf",.lp,.word "object",
    .comma,.word "proto",.rp,.semi] t
  let probes ← Read.probes p.mutates t.length t
  guard (!probes.isEmpty)
  pure ⟨p,es,probes⟩

end JsProof.Test262.ComputedHome

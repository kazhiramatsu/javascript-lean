import Test262UnmappedRead
import Test262ArgumentsMethods

/-! Keep actual values separate from initialized parameter values.
For a non-simple formal list, setup installs an empty parameter map and
the restricted callee property. The actual body still uses its original
strictness. An array pattern reads the first value from a fresh dense
or sparse literal, with no custom iterator or return method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.UnmappedScripts
open DescriptorScripts

open Objects

structure Prepared where
  extra : List V
  param : V
  heap : Store

def fallback (init : Scalar) (value : V) : Option V :=
  match value with
  | .primitive .undef => scalarValue init
  | other => some other

def firstElement (h : Store) (i : ObjectId) : Option V := do
  let o ← h.node i
  match o.own (Assign.indexKey 0) with
  | some (.data v ..) => return v
  | none => return .undef
  | _ => none

def prepare : Last → Option Prepared
  | .fallback init none => do return ⟨[],← scalarValue init,fresh⟩
  | .fallback init (some supplied) => do
    let value ← scalarValue supplied
    return ⟨[value],← fallback init value,fresh⟩
  | .rest supplied => do
    let values ← supplied.mapM scalarValue
    let (.normal v,h) ← array fresh (supplied.map some) | none
    return ⟨values,v,h⟩
  | .pattern items => do
    let (.normal (.object i),h) ← array fresh items | none
    return ⟨[.object i],← firstElement h i,h⟩

def build (p : Call) (x : V) (init : Prepared) (h : Store) (i : ObjectId) : ArgumentScripts.Frame :=
  ArgumentScripts.setup true p.frame [x,init.param] (bindName h p.out .undef) i

def start (p : Call) : Option ArgumentScripts.Frame := do
  let x ← scalarValue p.head
  let init ← prepare p.tail
  let (.normal (.object i),h) ← actuals init.heap (x :: init.extra) | none
  return build p x init h i

def observe (strict : Bool) (p : Call) : Option Bool := do
  let entry ← start p
  let last ← ArgumentScripts.execute strict false entry p.code
  let v ← DescriptorScripts.lookup last.heap p.out
  let expected ← scalarValue p.expected
  return Properties.same v expected

def checkCall (strict : Bool) (p : Call) : Bool :=
  p.admissible && (observe strict p).getD false

-- Only the arguments binding in an ordinary non-strict function with
-- no formals or local declarations is in scope for this production.
structure Binding where
  value : V
  deletable : Bool

def remove (b : Binding) : Bool × Option Binding :=
  if b.deletable then (true,none) else (false,some b)

def removeArguments (expected : Bool) : Bool := Id.run do
  let some entry := ArgumentScripts.enter false ⟨[],[],[]⟩ | return false
  let some value := DescriptorScripts.lookup entry.heap "arguments" | return false
  let (result,_) := remove ⟨value,false⟩
  return result == expected

def accepts (helper strict : Bool) : Program → Bool
  | .nonSimple p => checkCall strict p
  | .directive p => ArgumentScripts.check .strict helper p
  | .deletion expected => !strict && removeArguments expected

def check (m : Modes) (helper : Bool) (p : Program) : Bool :=
  (!m.includes false || accepts helper false p) && (!m.includes true || accepts helper true p)

end JsProof.Test262.UnmappedScripts

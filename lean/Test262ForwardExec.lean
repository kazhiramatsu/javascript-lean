import Test262ForwardRead
import Test262ForwardFlow

/-! The surrounding script sees argument-object effects and captured
variables. Wrapper formals and temporary return bindings are private
to the invocation. Its this binding is not observed by this grammar. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.ForwardScripts
open Objects Values

def install (h : Realm) (w : Wrapper) : Realm :=
  let (i,t) := h.allocate (CallbackScripts.routine w.activation.params.length)
  FrameScripts.bindName t w.name (.object i)

def Wrapper.run (strict : Bool) (functions : FrameScripts.Table) (h : Realm)
    (w : Wrapper) : Option (V × Realm) := do
  let m ← prepare strict (install h w) w.activation
  let t ← resume (install h w) m w.capture
  w.result.eval strict functions m t

def Caller.consume (v : V) (h : Realm) : Caller → Option Realm
  | .discard => some h
  | .bind name => some (FrameScripts.bindName h name v)
  | .truth => do
    let .primitive (.flag true) := v | none
    return h
  | .same negative s => do
    let expected ← DescriptorScripts.scalarValue s
    guard (ArrayScripts.same negative v expected)
    return h

def Script.hoist (file : Script) : Option (FrameScripts.Table × Realm) :=
  FrameScripts.instantiate [] initial (file.before ++ file.after)

def Script.run (strict : Bool) (file : Script) : Option Realm := do
  let (functions,h) ← file.hoist
  let t ← FrameScripts.execute strict functions h file.before
  let (v,u) ← file.wrapper.run strict functions t
  let z ← file.caller.consume v u
  FrameScripts.execute strict functions z file.after

def Caller.checks : Caller → Bool
  | .truth | .same .. => true
  | _ => false

def observed (file : Script) := file.caller.checks || file.after.any FrameScripts.asserts
def inMode (strict : Bool) (file : Script) := observed file && (file.run strict).isSome
def check (file : Script) := inMode false file && inMode true file

end JsProof.Test262.ForwardScripts

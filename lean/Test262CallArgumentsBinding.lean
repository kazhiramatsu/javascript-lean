import Test262CallArgumentsLoop

/-!
FunctionDeclarationInstantiation on the accepted simple forms and the single default expression. The initializer recognizes one parameter assignment and two possible body declarations. Each alternative is an independent activation, so identities 1 and 5 are local to that invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallArguments
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open Objects.Assign (indexKey lengthKey)
open Objects.Arguments (Binding visible size)
open ArgumentScripts (withMethods calleeDescriptor calleeKey)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Text)
open FunctionReturn (Frame Env enter)

namespace BindingScope

structure Context where
  inParameters : Bool := false
  initializer : Bool := false
  declaredFunction : Bool := false
  declaredLet : Bool := false

def Context.needed (c : Context) :=
  !c.inParameters && (c.initializer || !(c.declaredFunction || c.declaredLet))

def Context.unmapped (strict : Bool) (c : Context) := strict || c.initializer

structure Activation where
  frame : Frame
  arguments : Option Store

def install (strict : Bool) (c : Context) (args : List V) (captured : Env) : Activation :=
  let f := enter strict (if c.inParameters then ["arguments"] else []) args captured
  if c.needed then
    ⟨f.assign "arguments" (.object 1),some (make (c.unmapped strict) args)⟩
  else ⟨f,none⟩

def removeBinding (s : Activation) : Option (Bool × Activation) := do
  guard (!s.frame.strict)
  let _ ← FunctionReturn.fetch "arguments" s.frame.localNames
  pure (false,s)

def descriptor (s : Activation) (k : Objects.Key) : Option Descriptor := do
  let o ← (← s.arguments).node 1
  o.own k

theorem permanent (args : List V) (outer : Env) :
    removeBinding (install false {} args outer) = some (false,install false {} args outer) ∧
      (install false {} args outer).frame.get "arguments" = some (.object 1) := ⟨rfl,rfl⟩

theorem parameter (strict : Bool) (args : List V) (outer : Env) :
    let f := install strict {inParameters := true} args outer
    f.arguments = none ∧ f.frame.get "arguments" = some (args.head?.getD .undef) := by
  cases args <;> exact ⟨rfl,rfl⟩

theorem body_only (func : Bool) (lexical : Bool) :
    (Context.mk false false func lexical).needed = !(func || lexical) := rfl

theorem before_body (strict : Bool) (args : List V) (outer : Env) (f l : Bool) :
    let c := Context.mk false true f l
    let s := install strict c args outer
    s.frame.get "arguments" = some (.object 1) ∧ s.arguments = some (make true args) ∧
      descriptor s calleeKey = some (calleeDescriptor true 3) := by
  cases strict <;> exact ⟨rfl,rfl,callee true args⟩

/-- The initializer writes a global cell while evaluating the default.
The body-specific binding is introduced later in a separate scope. -/
structure Captured where
  global : Object
  parameters : Frame
  localBody : Frame
  args : Store

def initializeDefault (strict func : Bool) : Option Captured := do
  let s := install strict ⟨false,true,func,!func⟩ [] []
  let actuals ← s.arguments
  let v ← s.frame.get "arguments"
  let after ← VariableGlobal.write (VariableGlobal.global "args") (.name "args") v
  let params := s.frame.assign "x" v
  let body := (enter strict [] [] params.localNames).assign "arguments"
    (if func then .object 5 else .undef)
  pure ⟨after,params,body,actuals⟩

def saved (s : Captured) := VariableGlobal.value s.global (.name "args")

theorem snapshot (strict func : Bool) :
    ∃ s, initializeDefault strict func = some s ∧ saved s = some (.object 1) ∧
      s.parameters.get "arguments" = some (.object 1) ∧ s.localBody.get "x" = some (.object 1) ∧
      s.localBody.get "arguments" = some (if func then .object 5 else .undef) ∧
      s.args = make true [] ∧ count s.args = some (num 0) := by
  cases strict <;> cases func <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def prior (x : V) : Env := [("arguments",x),("THE_ANSWER",x)]

def ordinary (xs : List V) (env : Env) := (install false {} xs env).frame

def formal (xs : List V) (env : Env) := (install false {inParameters := true} xs env).frame

def overwrite (v : V) (args : List V) (afterReturn : Bool) : Option V := do
  let f := ordinary args [("THE_ANSWER",v)]
  if afterReturn then
    let .object _ ← f.get "arguments" | none
    pure (str "object")
  else
    let rhs ← f.get "THE_ANSWER"
    (f.assign "arguments" rhs).get "arguments"

theorem timing (v : V) (args : List V) :
    overwrite v args false = some v ∧ overwrite v args true = some (str "object") := ⟨rfl,rfl⟩

theorem shadow (v w : V) :
    (formal [] (prior v)).get "arguments" = some .undef ∧
    (formal [w] (prior v)).get "arguments" = some w ∧
    (ordinary [] (prior v)).get "arguments" = some (.object 1) ∧
    (ordinary [w] (prior v)).get "arguments" = some (.object 1) := ⟨rfl,rfl,rfl,rfl⟩

end BindingScope

end JsProof.Test262.CallArguments

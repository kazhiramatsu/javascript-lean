import Test262ValueChoiceStep
import Test262OptionalAccess

/-!
ECMA-262 16th edition §§6.2.5 and 13.3.9. Optional chaining retains reference records. The hook parameters separate property reads, computation of keys and argument lists, and application of a function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainFlow
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)

/-- A call receives the receiver retained by its reference. A regular
property uses base itself. A super reference can carry a different
receiver. The cut marker lasts for the rest of a continuous chain. -/
inductive Place where
  | value (v : V)
  | property (base raw receiver : V)
  | cut
  deriving Lean.ToExpr

def Place.thisValue : Place → V
  | .property _ _ receiver => receiver
  | _ => .undef

def Place.cutOff : Place → Bool
  | .cut => true
  | _ => false

def Place.group : Place → Place
  | .cut => .value .undef
  | other => other

inductive Action (I A : Type) where
  | index (key : I)
  | apply (args : A)
  deriving Lean.ToExpr

inductive Link (I A : Type) where
  | next (optional : Bool) (action : Action I A)
  | group
  deriving Lean.ToExpr

/-- The raw computed key is still an ECMAScript value. Its conversion
belongs to GetValue, after the reference has been made. -/
structure Ops (S I A : Type) where
  read : Heap S → V → V → V → Option (Outcome S V)
  index : Heap S → I → Option (Outcome S V)
  arguments : Heap S → A → Option (Outcome S (List V))
  invoke : Heap S → V → V → List V → Option (Outcome S V)

variable {S I A : Type}

def load (ops : Ops S I A) (h : Heap S) : Place → Option (Outcome S V)
  | .value v => some (.normal v,h)
  | .property base raw receiver => ops.read h base raw receiver
  | .cut => some (.normal .undef,h)

/-- Argument evaluation precedes invoking the callee. A non-callable
value is rejected by invoke only after the ordinary argument effects. -/
def perform (ops : Ops S I A) (p : Place) (v : V) (t : Heap S) :
    Action I A → Option (Outcome S Place)
  | .index i => chain (ops.index t i) fun raw u =>
    some (.normal (.property v raw v),u)
  | .apply a => chain (ops.arguments t a) fun xs u =>
    chain (ops.invoke u v p.thisValue xs) fun result w => some (.normal (.value result),w)

def Performed (ops : Ops S I A) (p : Place) (v : V) (t : Heap S) :
    Action I A → Outcome S Place → Prop
  | .index i => Flow (ops.index t i) fun raw u out =>
    out = (.normal (.property v raw v),u)
  | .apply a => Flow (ops.arguments t a) fun xs u =>
    Flow (ops.invoke u v p.thisValue xs) fun result w out => out = (.normal (.value result),w)

theorem perform_iff {ops : Ops S I A} {p v t a out} :
    perform ops p v t a = some out ↔ Performed ops p v t a out := by
  cases a with
  | index i =>
    rw [perform,Performed]
    apply chain_iff
    intro raw u z
    exact ⟨fun e => (Option.some.inj e).symm,fun e => congrArg some e.symm⟩
  | apply args =>
    rw [perform,Performed]
    apply chain_iff
    intro xs u z
    apply chain_iff
    intro result w o
    exact ⟨fun e => (Option.some.inj e).symm,fun e => congrArg some e.symm⟩

def step (ops : Ops S I A) (h : Heap S) (p : Place) :
    Link I A → Option (Outcome S Place)
  | .group => some (.normal p.group,h)
  | .next optional a =>
    if p.cutOff then some (.normal .cut,h) else
    chain (load ops h p) fun v t =>
      if optional && nullish v then some (.normal .cut,t) else perform ops p v t a

def Step (ops : Ops S I A) (h : Heap S) (p : Place) :
    Link I A → Outcome S Place → Prop
  | .group,out => out = (.normal p.group,h)
  | .next optional a,out =>
    if p.cutOff then out = (.normal .cut,h) else
    Flow (load ops h p) (fun v t z =>
      if optional && nullish v then z = (.normal .cut,t) else Performed ops p v t a z) out

theorem step_iff {ops : Ops S I A} {h p l out} :
    step ops h p l = some out ↔ Step ops h p l out := by
  cases l with
  | group => exact ⟨fun e => (Option.some.inj e).symm,fun e => congrArg some e.symm⟩
  | next optional a =>
    rw [step,Step]
    cases p.cutOff with
    | true => exact ⟨fun e => (Option.some.inj e).symm,fun e => congrArg some e.symm⟩
    | false =>
      apply chain_iff
      intro v t z
      cases optional && nullish v with
      | true => exact ⟨fun e => (Option.some.inj e).symm,fun e => congrArg some e.symm⟩
      | false => exact perform_iff

end JsProof.Test262.ChainFlow

import Test262StringCodesRealm

/-! All argument expressions, including wrapper allocation and fresh
functions, precede the first ToNumber. This profile excludes abrupt
completion of argument evaluation itself. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCodes
open Objects
open StringScripts (World)
open StringCalls (Input args ops)

structure Call where
  method : Method
  inputs : List Input
  deriving Repr, Lean.ToExpr

def dispatch (h : World) (c : Call) : Option (Result × World) := do
  let (vs,t) ← args c.inputs h
  walk ops c.method t [] vs

def Dispatched (h : World) (c : Call) (out : Result × World) :=
  ∃ vs t, StringCalls.Arguments c.inputs h vs t ∧ Walk ops c.method t [] vs out

theorem dispatched (ok : dispatch h c = some out) : Dispatched h c out := by
  obtain ⟨⟨vs,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  exact ⟨vs,t,StringCalls.evaluated first,walk_iff.mp rest⟩

def invoke (h : World) (c : Call) : Option (Result × World) := do
  let t ← select h c.method
  dispatch t c

def Invoked (h : World) (c : Call) (out : Result × World) :=
  ∃ t, Selected h c.method t ∧ Dispatched t c out

theorem invoked (ok : invoke h c = some out) : Invoked h c out := by
  obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp ok
  exact ⟨t,selected first,dispatched rest⟩

theorem normal_valid (ok : Invoked h c (.text s,t)) : Values.Text.Representable s := by
  obtain ⟨_,_,_,_,_,run⟩ := ok
  exact run.success

end JsProof.Test262.StringCodes

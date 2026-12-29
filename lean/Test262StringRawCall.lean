import Test262StringRawArguments

/-! All actual arguments are evaluated before the first observable
property read of the method body. typeof or truthiness shortcuts cannot
replace ToObject or an abrupt conversion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringRaw
open Objects
open StringScripts (World State)
open Values (Text)

structure Call where
  receiver : Template
  substitutions : List StringCalls.Input
  deriving Repr, Lean.ToExpr

def invoke (h : World) (c : Call) : Option (Outcome State Text) := do
  let a ← select h
  let (v,b) ← template a c.receiver
  let (args,u) ← StringCalls.args c.substitutions b
  Objects.StringRaw.invoke ops u v args 64

def Invoked (h : World) (c : Call) (out : Outcome State Text) :=
  ∃ a v b args u work,
    Selected h a ∧ Evaluated a c.receiver v b ∧
    StringCalls.Arguments c.substitutions b args u ∧
    Objects.StringRaw.Executes ops u v args out work ∧ work ≤ 64

theorem invoked (ok : invoke h c = some out) : Invoked h c out := by
  obtain ⟨a,method,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,b⟩,first,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨args,u⟩,actuals,step⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨work,result,bound⟩ := Objects.StringRaw.invoke_iff.mp step
  exact ⟨a,v,b,args,u,work,selected method,evaluated first,
    StringCalls.evaluated actuals,result,bound⟩

def result : Objects.Completion Text → StringCodes.Result
  | .normal s => .text s
  | .throwValue e => .thrown e
  | .typeError => .typeError

def assertion (h : World) (c : Call) (want : StringCodes.Expected) : Option World := do
  let (r,t) ← invoke h c
  if StringCodes.observe t (result r) want then some t else none

def Observed (h : World) (c : Call) (want : StringCodes.Expected) (t : World) :=
  ∃ r, Invoked h c (r,t) ∧ StringCodes.Observed t (result r) want

theorem observed (ok : assertion h c want = some t) : Observed h c want t := by
  obtain ⟨⟨r,u⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
  dsimp only at done
  split at done
  next good => cases done; exact ⟨r,invoked hit,StringCodes.observed good⟩
  next => cases done

end JsProof.Test262.StringRaw

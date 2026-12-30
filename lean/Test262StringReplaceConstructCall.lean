import Test262StringReplaceConstructBody

/-! Resolve the method before evaluating the search term or
constructing the dynamic replacement. No user-selected constructors
or newly compiled functions can run outside this ordinary call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceConstruct
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open JsProof.Test262.DynamicFunction (Host)

structure Program where
  receiver : StringReplacePlain.Subject
  pattern : Pattern
  argument : Option Text
  expected : Text
  deriving Lean.ToExpr

structure Invocation where
  base : Objects.Value
  query : Objects.Value
  code : Code
  fn : ObjectId

def prepare (host : Host) (p : Program) : Option (Invocation × World) := do
  let h ← start p.pattern
  let (f,t) ← StringReplacePlain.receive h p.receiver
  let u ← StringPatternBorrow.select f .replace t
  let q ← first u p.pattern
  let (c,i,w) ← construct host u p.argument
  return (⟨f.receiver,q,c,i⟩,w)

def Prepared (host : Host) (p : Program) (x : Invocation) (w : World) :=
  ∃ h f t u, Started p.pattern h ∧ StringReplacePlain.Received h p.receiver f t ∧
    StringPatternBorrow.Selected f .replace t u ∧ First u p.pattern x.query ∧
    Created host u p.argument x.code x.fn w ∧ x.base = f.receiver

theorem prepared (ok : prepare host p = some (x,w)) : Prepared host p x w := by
  obtain ⟨h,openEnv,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨f,t⟩,recv,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,lookup,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨q,search,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨c,i,_⟩,create,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨h,f,t,u,started openEnv,StringReplacePlain.received recv,
    StringPatternBorrow.selected lookup,first_ok search,created create,rfl⟩

def Invocation.ops (x : Invocation) := StringCallback.ops x.fn (callback x.fn x.code)

def Invocation.request (x : Invocation) : Strings.Replacement.Request :=
  ⟨.once,x.base,x.query,.object x.fn⟩

theorem called (x : Invocation)
    (ok : x.ops.strings.conversion.call h (.object x.fn) .undef args = some out) :
    Returned h x.fn args x.code out := by
  rw [Invocation.ops,StringCallback.invoke] at ok
  exact returned ok

end JsProof.Test262.StringReplaceConstruct

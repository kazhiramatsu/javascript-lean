import Test262RegExpCaptureResetCheck

/-! Only exec supplies the result identity. Resolve the input and
lastIndex before inspecting the expected values. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpCaptureReset
open Objects
open Values (Text Datum Number)
open StringScripts (World getter)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpExecArguments (read Saw saw)

def run (p : Program) : Option World := do
  let rx ← RegExpContext.literal p.source
  let (i,h) ← setup p rx
  let (.normal (some j),t) ← RegExpContext.invoke rx.rule i .exec (.text p.subject) h | none
  inspect p j t

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ rx i h j t u, RegExpContext.literal p.source = some rx ∧
    rx.rule.body.upper ≤ rx.rule.count ∧ rx.rule.count = rx.rule.body.slots.length ∧
    Prepared p rx i h ∧
    RegExpContext.Invoked rx.rule i .exec (.text p.subject) h (.normal (some j),t) ∧
    Inspected p j t u ∧ run p = some u

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok; cases ok
  | some u =>
    have whole := hit
    obtain ⟨rx,form,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨i,h⟩,ready,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨out,t⟩,called,rest⟩ := Assign.bind_some_iff.mp rest
    cases out with
    | typeError | throwValue => cases rest
    | normal answer =>
      cases answer with
      | none => cases rest
      | some j =>
        obtain ⟨bounded,count⟩ := RegExpContext.bounded form
        exact ⟨rx,i,h,j,t,u,form,bounded,count,prepared ready,
          RegExpContext.invoked called,inspected rest,whole⟩

end JsProof.Test262.RegExpCaptureReset

import Test262StringTrimApply

/-! Resolve .call before its argument, or create the named receiver
first and resolve trim on that value. An optional second observation
calls toString on the original receiver. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringTrimBox
open Objects
open StringScripts (World)
open Values (Text)
open StringTrim

structure Program where
  make : StringCreation.Invocation
  borrowed : Bool
  expected : Text
  again : Option Text
  deriving Lean.ToExpr

def prepare (p : Program) : Option (Objects.Value × World) := do
  if p.borrowed then
    let h ← loan initial
    let (.normal x,t) ← StringCreation.invoke h p.make | none
    return (x,t)
  else
    let (.normal x,h) ← StringCreation.invoke initial p.make | none
    let t ← locate trim h x
    return (x,t)

inductive Prepared (p : Program) (x : Objects.Value) (t : World) : Prop where
  | direct : p.borrowed = false →
      StringCreation.Invoked initial p.make (.normal x,h) →
      StringMethodLoan.Resolved trim h x t → Prepared p x t
  | borrowed : p.borrowed = true → Loan initial h →
      StringCreation.Invoked h p.make (.normal x,t) → Prepared p x t

theorem prepared (ok : prepare p = some (x,t)) : Prepared p x t := by
  unfold prepare at ok
  cases used : p.borrowed <;> rw [used] at ok
  · simp only [Bool.false_eq_true,ite_false] at ok
    obtain ⟨⟨c,h⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | typeError | throwValue => cases rest
    | normal v =>
      obtain ⟨u,found,last⟩ := Assign.bind_some_iff.mp rest
      cases last
      exact .direct used (StringCreation.invoke_iff.mp made) (located found)
  · simp only [ite_true] at ok
    obtain ⟨h,called,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,u⟩,made,last⟩ := Assign.bind_some_iff.mp rest
    cases c <;> cases last
    exact .borrowed used (loaned called) (StringCreation.invoke_iff.mp made)

def execute (p : Program) := do
  let (v,h) ← prepare p
  let t ← examine StringCalls.ops h v p.expected
  readback t v p.again

def Verified (p : Program) := ∃ v h t w, Prepared p v h ∧
  Trimmed StringCalls.ops h v p.expected t ∧ Readback t v p.again w

def check (p : Program) := (execute p).isSome

theorem verified (ok : check p = true) : Verified p := by
  cases hit : execute p with
  | none => rw [check,hit] at ok; cases ok
  | some w =>
    obtain ⟨⟨v,h⟩,start,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨t,seen,last⟩ := Assign.bind_some_iff.mp rest
    exact ⟨v,h,t,w,prepared start,examined seen,read_back last⟩

end JsProof.Test262.StringTrimBox

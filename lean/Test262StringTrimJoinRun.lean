import Test262StringPlus
import Test262StringTrimTerms

/-! Build two strings by evaluating addition chains. The second
binding can refer to the first and the assertion reads both. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringTrimJoin
open Objects
open StringTrim
open StringScripts (World)
open Values (Text)

structure Program where
  original : StringPlus.Expr
  padded : StringPlus.Expr
  deriving Lean.ToExpr

def execute (p : Program) := do
  let (s,h) ← StringPlus.eval initial none p.original
  let (output,t) ← StringPlus.eval h (some s) p.padded
  let receiver := Objects.Value.primitive (.text output)
  let u ← locate trim t receiver
  examine StringCalls.ops u receiver s

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ s h output t u w,
    StringPlus.Linked none initial p.original.head p.original.rest s h ∧
    StringPlus.Linked (some s) h p.padded.head p.padded.rest output t ∧
    StringMethodLoan.Resolved trim t (.primitive (.text output)) u ∧
    Trimmed StringCalls.ops u (.primitive (.text output)) s w

theorem verified (ok : check p = true) : Verified p := by
  cases hit : execute p with
  | none => rw [check,hit] at ok;cases ok
  | some w =>
    unfold execute at hit
    obtain ⟨⟨s,h⟩,first,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨output,t⟩,second,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨u,fn,test⟩ := Assign.bind_some_iff.mp rest
    exact ⟨s,h,output,t,u,w,StringPlus.linked first,StringPlus.linked second,located fn,
      examined test⟩

end JsProof.Test262.StringTrimJoin

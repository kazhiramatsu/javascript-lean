import Test262RegExpUnicodeSplitSite

/-! A direct Unicode split followed by checks of the result array.
All expectations consume the completed heap and actual array identity. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeSplit
open Objects
open Values (Text)
open RegExpParts (Literal inspect Observed observed)
open RegExpProtocol (prepare Prepared prepared)

structure Program where
  pattern : Literal
  subject : Text
  goals : List RegExpItems.Goal
  deriving Lean.ToExpr

def arg (p : Program) := Objects.Value.primitive (.text p.subject)

def run (p : Program) : Option StringScripts.World := do
  let (src,v,t) ← prepare .split none RegExpItems.initial (.literal p.pattern.parsed)
  let out ← RegExpSplit.run (ops src p.pattern) t v (arg p) .undef
  inspect (.array p.goals) out

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ src v t out u, Prepared .split none RegExpItems.initial (.literal p.pattern.parsed) src v t ∧
    RegExpSplit.Applied (ops src p.pattern) t v (arg p) .undef out ∧ Observed (.array p.goals) out u

theorem verified (ok : check p = true) : Verified p := by
  cases result : run p with
  | none => rw [check,result] at ok;cases ok
  | some u =>
    rw [run] at result
    obtain ⟨⟨src,v,t⟩,pre,rest⟩ := Assign.bind_some_iff.mp result
    obtain ⟨out,hit,done⟩ := Assign.bind_some_iff.mp rest
    have ran := RegExpSplit.run_iff.mp hit
    exact ⟨src,v,t,out,u,prepared pre,ran,observed rfl ran done⟩

end JsProof.Test262.RegExpUnicodeSplit

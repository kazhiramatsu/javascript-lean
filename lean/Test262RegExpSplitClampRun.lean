import Test262RegExpSplitClampSite

/-! Require the complete direct call and array observations. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitClamp
open Objects
open RegExpSplitRealm (initial)
open RegExpMatch (resolve Resolved resolved)

structure Program where
  pat : RegExpParts.Literal
  subject : Values.Text
  body : RegExpSplitDynamic.Body
  goals : List RegExpItems.Goal
  deriving Lean.ToExpr

def run (p : Program) : Option StringScripts.World := do
  let (s,t) ← start p.pat initial
  if resolve t (RegExpProtocol.Kind.split.path s.i) then
    let out ← RegExpSplit.run (s.ops p.pat p.body) t (.object s.i)
      (.primitive (.text p.subject)) .undef
    RegExpParts.inspect (.array p.goals) out
  else none

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ s t out u, Started p.pat initial s t ∧ Resolved t (RegExpProtocol.Kind.split.path s.i) ∧
    RegExpSplit.Applied (s.ops p.pat p.body) t (.object s.i) (.primitive (.text p.subject))
      .undef out ∧ RegExpParts.Observed (.array p.goals) out u

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some u =>
    rw [run] at hit
    obtain ⟨⟨s,t⟩,made,rest⟩ := Assign.bind_some_iff.mp hit
    dsimp only at rest
    split at rest
    next found =>
      obtain ⟨out,ran,done⟩ := Assign.bind_some_iff.mp rest
      have applied := RegExpSplit.run_iff.mp ran
      exact ⟨s,t,out,u,started made,resolved found,applied,RegExpParts.observed rfl applied done⟩
    next => cases rest

end JsProof.Test262.RegExpSplitClamp

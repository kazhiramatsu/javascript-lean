import Test262RegExpGroupsCall

/-! A non-global custom exec returns a fresh data object. Both
functions and every captured variable persist across the script. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGroups
open StringScripts (World)
open RegExpCallback (Context)

structure Program where
  names : Names
  source : RegExpSyntax.Literal
  fields : Fields
  rows : List Row
  deriving Lean.ToExpr

def execute (n : Names) (c : Context) : World → List Row → Option World
  | h,[] => some h
  | h,p :: tail => (step n c h p).bind fun t => execute n c t tail

inductive Script (n : Names) (c : Context) : World → List Row → World → Prop where
  | nil : Script n c h [] h
  | cons : Step n c h p t → Script n c t tail u → Script n c h (p :: tail) u

theorem trace (ok : execute n c h rows = some t) : Script n c h rows t := by
  induction rows generalizing h with
  | nil => cases ok;exact .nil
  | cons p rest ih =>
    rw [execute] at ok
    obtain ⟨u,first,last⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih last)

def run (p : Program) : Option World := do
  let (c,h) ← setup p.names p.source (exec p.names.group p.fields)
  execute p.names c h p.rows

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ c h t, Ready p.names p.source (exec p.names.group p.fields) c h ∧ Script p.names c h p.rows t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some t =>
    rw [run] at hit
    obtain ⟨⟨c,h⟩,pre,rest⟩ := Objects.Assign.bind_some_iff.mp hit
    exact ⟨c,h,t,ready pre,trace rest⟩

end JsProof.Test262.RegExpGroups

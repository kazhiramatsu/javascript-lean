import Test262RegExpShadowRun
import Test262RegExpResultProbeVerify

/-! An ordinary exec array can carry an own undefined groups property.
The propertyHelper writes, restores and deletes the cell. Later calls
must run on the changed heap. A new exec can create a distinct own cell
even when Array.prototype.groups was installed in the meantime. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpShadowDescriptor
open Objects
open Values (Text Number)
open StringScripts (World)
open RegExpShadow (Statement Context Original original Executed execute)
open RegExpResultProbe (Flags VerifiedAt verify)
open Assignments (ascii)


structure Program where
  rx : RegExpAlternative.Literal
  subject : Text
  observations : List Statement
  flags : Flags
  following : List Statement
  deriving Lean.ToExpr

def start (p : Program) : Option (Context × World) := do
  let (c,h) ← original p.rx p.subject
  return (c,← execute c p.observations h)

def probe (p : Program) (c : Context) (h : World) :=
  verify h c.result (ascii "groups") p.flags

def complete (p : Program) : Option World := do
  let (c,h) ← start p
  let u ← probe p c h
  execute c p.following u

def check (p : Program) := (complete p).isSome

def Verified (p : Program) :=
  ∃ c h t u v, Original p.rx p.subject c h ∧ Executed c p.observations h t ∧
    VerifiedAt t c.result (ascii "groups") p.flags u ∧ Executed c p.following u v

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rw [check] at ok
  cases done : complete p with
  | none => rw [done] at ok;cases ok
  | some h =>
    obtain ⟨⟨c,t⟩,prior,after⟩ := Assign.bind_some_iff.mp done
    obtain ⟨⟨x,a⟩,call,rest⟩ := Assign.bind_some_iff.mp prior
    obtain ⟨u,visible,bound⟩ := Assign.bind_some_iff.mp rest
    cases bound
    obtain ⟨v,verified,continued⟩ := Assign.bind_some_iff.mp after
    exact ⟨_,_,_,_,_,RegExpShadow.original_exec call,RegExpShadow.executed visible,
      RegExpResultProbe.verified_at verified,RegExpShadow.executed continued⟩

theorem survived {p : Program} (ok : Verified p) :
    ∃ c t u v, VerifiedAt t c.result (ascii "groups") p.flags u ∧
      (∃ o, u.node c.result = some o ∧ o.own RegExpUnit.groupsKey = none) ∧
      Executed c p.following u v := by
  obtain ⟨c,_,t,u,v,_,_,tested,steps⟩ := ok
  obtain ⟨_,o,_,node,empty,_⟩ := tested.deleted
  exact ⟨c,t,u,v,tested,⟨o,node,empty⟩,steps⟩

end JsProof.Test262.RegExpShadowDescriptor

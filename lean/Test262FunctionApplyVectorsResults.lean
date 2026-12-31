import Test262FunctionApplyVectorsTrace

/-! Each of the first two calls uses a fresh steps array. The third call appends to the second array with no intervening reset. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionApplyVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)

open FunctionThis (Family)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)
open FunctionCallVectors (same)
open FunctionDispatch.Effects (applyWith returned_iff Failed failed_iff)

def mark (strict : Bool) := if strict then nan else pi
def receiver (strict : Bool) := if strict then Value.primitive .null else selfId
def before (h : World) := reset {h with extra := {h.extra with seen := text "not seen"}}

def row (p : Plan) (h : World) (strict : Bool) (e : Expected) : Option World := do
  let (.normal (.object i),t) ← invoke p (before h) strict (receiver strict) (mark strict) | none
  guard (same t.extra.seen e.receiver)
  guard (matchesFields t t.extra.steps e.log)
  guard (matchesFields t i e.result)
  return t

def Row (p : Plan) (h : World) (strict : Bool) (e : Expected) (t : World) :=
  ∃ i, Called p (before h) strict (receiver strict) (mark strict) (.object i) t ∧
    same t.extra.seen e.receiver = true ∧ Seen t t.extra.steps e.log ∧ Seen t i e.result

theorem complete {p h strict e t} (ok : row p h strict e = some t) : Row p h strict e t := by
  obtain ⟨out,invoked,next⟩ := Assign.bind_some_iff.mp ok
  split at next
  next i s =>
    obtain ⟨identity,more⟩ := DescriptorScripts.guard_then.mp next
    obtain ⟨log,more⟩ := DescriptorScripts.guard_then.mp more
    obtain ⟨res,eq⟩ := DescriptorScripts.guard_then.mp more
    cases eq
    exact ⟨i,called invoked,identity,seen log,seen res⟩
  next => cases next

structure Rows where
  plan : Plan
  first : Expected
  second : Expected
  last : V
  expected : V
  deriving Repr, Lean.ToExpr

def finish (r : Rows) : Option World := do
  let h ← install r.plan
  let s ← row r.plan h false r.first
  let t ← row r.plan s true r.second
  let (.normal (.object _),u) ← invoke r.plan t true r.last nan | none
  guard (same u.extra.seen r.expected)
  return u

def Finished (r : Rows) :=
  ∃ h s t u j, Objects.Set inert getters 0 (indexKey 2) (num r.plan.number) (.object 0) 1 (.normal true,h) ∧
    Row r.plan h false r.first s ∧ Row r.plan s true r.second t ∧
    Called r.plan t true r.last nan (.object j) u ∧ same u.extra.seen r.expected = true

theorem finished {r u} (ok : finish r = some u) : Finished r := by
  unfold finish at ok
  cases write : install r.plan with
  | none => rw [write] at ok; cases ok
  | some h =>
    rw [write] at ok
    change (do
      let s ← row r.plan h false r.first
      let t ← row r.plan s true r.second
      let (.normal (.object _),x) ← invoke r.plan t true r.last nan | none
      guard (same x.extra.seen r.expected)
      return x) = some u at ok
    obtain ⟨s,a,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨t,b,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨out,invoked,more⟩ := Assign.bind_some_iff.mp more
    split at more
    next j w =>
      obtain ⟨yes,eq⟩ := DescriptorScripts.guard_then.mp more
      cases eq
      exact ⟨h,s,t,u,j,installed write,complete a,complete b,called invoked,yes⟩
    next => cases more

end JsProof.Test262.FunctionApplyVectors

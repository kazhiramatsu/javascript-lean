import Test262RegExpSplitCaptureObserve
import Test262RegExpSplitBorrow

/-! Reassign data flags between calls on one receiver. The public
split result and the constructor's own recordings are independent
observations on the returned heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitCapture
open Objects
open StringScripts (World getter)
open RegExpMatchReject (put written)
open Strings.Protocol (flags)
open RegExpSplitBorrow (Request Ran ran)

structure Row where
  flags : Option Values.Text
  request : Request
  expected : Expected
  deriving Lean.ToExpr

structure Program where
  src : Source
  body : Body
  rows : List Row
  deriving Lean.ToExpr

def update (s : Site) (h : World) : Option Values.Text → Option World
  | none => some h
  | some x => put h s.receiver flags (.primitive (.text x))

inductive Updated (s : Site) (h : World) : Option Values.Text → World → Prop where
  | idle : Updated s h none h
  | write : Objects.Set getter h s.receiver flags (.primitive (.text x)) (.object s.receiver)
      3 (.normal true,t) → Updated s h (some x) t

theorem updated (hit : update s h flag = some t) : Updated s h flag t := by
  cases flag with
  | none => cases hit;exact .idle
  | some => exact .write (written hit)

def step (p : Program) (s : Site) (h : World) (r : Row) : Option World := do
  let t ← update s h r.flags
  let u ← RegExpSplitBorrow.run (s.ops p.src p.body) t s.receiver r.request
  if inspect s u p.body.sink r.expected then return u else none

def Step (p : Program) (s : Site) (h : World) (r : Row) (u : World) :=
  ∃ t, Updated s h r.flags t ∧ Ran (s.ops p.src p.body) t s.receiver r.request u ∧
    Observed s u p.body.sink r.expected

theorem stepped (ok : step p s h r = some u) : Step p s h r u := by
  obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨w,call,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next good => cases rest;exact ⟨t,updated first,ran rfl call,observed good⟩
  next => cases rest

def run (p : Program) (s : Site) : World → List Row → Option World
  | h,[] => some h
  | h,r :: rest => do
    let t ← step p s h r
    run p s t rest

inductive Executed (p : Program) (s : Site) : World → List Row → World → Prop where
  | nil : Executed p s h [] h
  | cons : Step p s h r t → Executed p s t rest u → Executed p s h (r :: rest) u

theorem executed (ok : run p s h rows = some u) : Executed p s h rows u := by
  induction rows generalizing h with
  | nil => cases ok;exact .nil
  | cons r rest ih =>
    rw [run] at ok
    obtain ⟨t,first,next⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih next)

def check (p : Program) :=
  match setup p.src with
  | none => false
  | some (s,t) => (run p s t p.rows).isSome

def Verified (p : Program) := ∃ s t u, Ready p.src s t ∧ Executed p s t p.rows u

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next s t made =>
    cases hit : run p s t p.rows with
    | none => rw [hit] at ok;cases ok
    | some u => exact ⟨s,t,u,ready made,executed hit⟩

end JsProof.Test262.RegExpSplitCapture

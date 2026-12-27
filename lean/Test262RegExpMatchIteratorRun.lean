import Test262RegExpMatchInput

/-! Ordinary assignments and descriptor creation lead to a fresh
matcher. Native execution runs through the lookup of exec at each
active request. The validator list only observes the resulting heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatchIterator
open Objects
open RegExpMatch
open RegExpMatchInput (Change Prepared setup prepared)
open Strings.RegExpIteration (Match)
open StringScripts (World)

structure Row where
  literal : Literal
  change : Change
  subject : Values.Text
  expected : List Match
  deriving Lean.ToExpr

structure Program where
  requests : List Row
  deriving Lean.ToExpr

def absent : Callback Unit := fun _ _ _ _ => none

def step (h : World) (x : Row) : Option World := do
  if x.literal.valid then
    let (site,arg) ← setup h x.literal x.subject x.change
    let (.normal q,u) ← site.execute absent arg | none
    let _ ← RegExpSteps.compile q.matcher
    RegExpSteps.compare q .active u x.expected
  else none

def Checked (h : World) (x : Row) (t : World) :=
  x.literal.valid = true ∧ ∃ site arg q u code,
    Prepared h x.literal x.subject x.change site arg ∧ site.Executed absent arg (.normal q,u) ∧
    RegExpSteps.compile q.matcher = some code ∧ RegExpSteps.Compared q .active u x.expected t

theorem checked (ok : step h x = some t) : Checked h x t := by
  unfold step at ok
  split at ok
  next valid =>
    obtain ⟨⟨site,arg⟩,start,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,u⟩,built,rest⟩ := Assign.bind_some_iff.mp rest
    cases c with
    | typeError | throwValue => cases rest
    | normal q =>
      obtain ⟨code,compile,trace⟩ := Assign.bind_some_iff.mp rest
      exact ⟨valid,site,arg,q,u,code,prepared start,Site.executed built,compile,
        RegExpSteps.compared trace⟩
  next => cases ok

def run : World → List Row → Option World
  | h,[] => some h
  | h,x :: xs => (step h x).bind fun t => run t xs

inductive Trace : World → List Row → World → Prop where
  | nil : Trace h [] h
  | cons : Checked h x t → Trace t xs u → Trace h (x :: xs) u

theorem traced (ok : run h xs = some t) : Trace h xs t := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨u,hit,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (checked hit) (ih rest)

def check (p : Program) := (run initial.heap p.requests).isSome

def Verified (p : Program) := ∃ t, Trace initial.heap p.requests t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run initial.heap p.requests with
  | none => rw [hit] at ok;cases ok
  | some t => exact ⟨t,traced hit⟩

end JsProof.Test262.RegExpMatchIterator

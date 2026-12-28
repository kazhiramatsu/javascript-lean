import ObjectRegExpLiteralBehind
import Test262RegExpLegacyPattern

/-! Every assertion creates a fresh object. Method resolution, input
conversion, exec dispatch and the resulting heap precede the next row. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLegacyBehind
open Objects
open Values (Text)
open StringScripts (World)
open RegExpLiteralBehind (Rule)
open RegExpContext (initial inspectExec CheckedExec checked_exec)
open RegExpCursor (Method)
open RegExpSteps (ops)

structure Row where
  code : Rule
  input : Text
  truth : Bool
  deriving Lean.ToExpr

abbrev Program := List Row

def fresh (h : World) := StringFlags.create ⟨h,{}⟩ []

def step (h : World) (r : Row) : Option World := do
  let (i,t) := fresh h
  if (Method.test.lookup i).check t.heap then
    let (.normal s,u) ← Strings.toText ops.strings t.heap (.primitive (.text r.input)) | none
    if inspectExec i u .test then
      let (.normal a,z) ← RegExpLiteralBehind.run ops r.code u i s | none
      if a.isSome = r.truth then return z else none
    else none
  else none

def Step (h : World) (r : Row) (z : World) :=
  let (i,t) := fresh h
  h.node i = none ∧ t.heap.node i = some StringFlags.literal ∧
  StringFlags.original t.scope i = some [] ∧ (Method.test.lookup i).Read t.heap ∧
  ∃ s u a, Strings.Coerced ops.strings t.heap (.primitive (.text r.input)) .string
    ops.strings.codec.asText (.normal s,u) ∧ CheckedExec i u .test ∧
    RegExpLiteralBehind.Executed ops r.code u i s (.normal a,z) ∧ a.isSome = r.truth

theorem stepped (ok : step h r = some z) : Step h r z := by
  have new := StringFlags.fresh ⟨h,{}⟩ []
  refine ⟨new.1,new.2.1,new.2.2.1,?_⟩
  unfold step at ok
  dsimp only at ok
  split at ok
  next seen =>
    refine ⟨RegExpMatch.Lookup.read seen,?_⟩
    obtain ⟨⟨v,u⟩,conv,rest⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | throwValue | typeError => cases rest
    | normal s =>
      dsimp only at rest
      split at rest
      next found =>
        obtain ⟨⟨a,w⟩,called,finish⟩ := Assign.bind_some_iff.mp rest
        cases a with
        | throwValue | typeError => cases finish
        | normal answer =>
          dsimp only at finish
          split at finish
          next expected =>
            cases finish
            exact ⟨s,u,answer,Strings.coerce_iff.mp conv,checked_exec found,
              RegExpLiteralBehind.run_iff.mp called,expected⟩
          next => cases finish
      next => cases rest
  next => cases ok

def run : World → List Row → Option World
  | h,[] => some h
  | h,r :: rs => do run (← step h r) rs

inductive Ran : World → List Row → World → Prop where
  | done : Ran x [] x
  | next : Step x r y → Ran y rs z → Ran x (r::rs) z

theorem ran (ok : run x rs = some z) : Ran x rs z := by
  induction rs generalizing x with
  | nil => cases ok;exact .done
  | cons r rs ih =>
    obtain ⟨y,head,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped head) (ih rest)

def check (p : Program) := (run initial p).isSome

def Verified (p : Program) := ∃ z, Ran initial p z

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run initial p with
  | none => rw [hit] at ok;cases ok
  | some z => exact ⟨z,ran hit⟩

end JsProof.Test262.RegExpLegacyBehind

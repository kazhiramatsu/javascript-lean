import Test262RegExpDirectionalCall
import Test262RegExpGroupViewArrays

/-! Each assertion creates its own RegExp literal. No declaration,
shared receiver or retained result is in scope. Resetting unreachable
allocations keeps only the same pristine observable realm projection.
The comparison reads length and every entry of the real returned array. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

namespace JsProof.Test262.RegExpDirectional
open Objects
open Objects.RegExpDirections (Term Rule Dir)
open Values (Text Datum)

open StringScripts (World)
open RegExpGroupView (checkArray ComparedTo compared)

inductive Expected where
  | null
  | array (xs : List Datum)
  deriving Lean.ToExpr, Repr

structure Row where
  method : Method
  pattern : Literal
  input : Text
  expected : Expected
  deriving Lean.ToExpr, Repr

def inspect (h : World) : Objects.Value → Expected → Option World
  | .primitive .null,.null => some h
  | .object id,.array xs => checkArray h id xs
  | _,_ => none

inductive Observed (h : World) : Objects.Value → Expected → World → Prop where
  | null : Observed h (.primitive .null) .null h
  | array : ComparedTo h i xs t → Observed h (.object i) (.array xs) t

theorem observed (ok : inspect h v e = some t) : Observed h v e t := by
  unfold inspect at ok
  split at ok
  · cases ok;exact .null
  · exact .array (compared ok)
  · cases ok

def run (r : Row) : Option World := do
  guard (Strings.allowed r.input)
  let (v,h) ← call r.pattern r.input StringPattern.initial r.method
  inspect h v r.expected

def Ran (r : Row) (t : World) :=
  Text.Representable r.input ∧ ∃ v h, Called r.pattern r.input StringPattern.initial r.method v h ∧
    Observed h v r.expected t

theorem ran (ok : run r = some t) : Ran r t := by
  obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,h⟩,hit,done⟩ := Assign.bind_some_iff.mp rest
  exact ⟨Strings.allowed_iff.mp (GeneratorMeta.guarded valid),v,h,called hit,observed done⟩

abbrev Program := List Row

def every (rs : Program) := rs.all (fun r => (run r).isSome)

def check (p : Program) := !p.isEmpty && every p

inductive All : Program → Prop where
  | empty : All []
  | step : Ran r t → All rs → All (r::rs)

def Verified (p : Program) := p ≠ [] ∧ All p

theorem executed (ok : every xs = true) : All xs := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases hit : run x with
    | none => change (run x).isSome = true at yes;rw [hit] at yes;cases yes
    | some v => exact .step (ran hit) (ih rest)

theorem add (left : All xs) (right : All ys) : All (xs ++ ys) := by
  induction left with
  | empty => exact right
  | step h _ ih => exact .step h ih

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨more,steps⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨(fun empty => by cases empty;cases more),executed steps⟩

end JsProof.Test262.RegExpDirectional

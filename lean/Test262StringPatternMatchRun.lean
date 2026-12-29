import Test262StringPatternLoop

/-! The optional expected array precedes the text binding in this
fragment. Repeated matches receive the previous result heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.StringPatternMatch
open Values (Datum Text)
open StringPatternValues
open StringScripts (World)

structure Program where
  entries : Option (List Datum)
  subject : Text
  operations : List Operation
  deriving Lean.ToExpr

def prepare (s : Text) : Option (List Datum) → Option (Frame × World)
  | none => some (⟨s,none,none⟩,StringPattern.initial)
  | some xs => do
    let (a,t) ← literal StringPattern.initial xs
    return (⟨s,some a,none⟩,t)

inductive Prepared (s : Text) : Option (List Datum) → Frame → World → Prop where
  | direct : Prepared s none ⟨s,none,none⟩ StringPattern.initial
  | withArray : Allocated StringPattern.initial xs a t → Prepared s (some xs) ⟨s,some a,none⟩ t

theorem prepared (ok : prepare s entries = some (f,t)) : Prepared s entries f t := by
  cases entries with
  | none => cases ok;exact .direct
  | some =>
    rw [prepare] at ok
    obtain ⟨⟨_,_⟩,arr,done⟩ := Objects.Assign.bind_some_iff.mp ok
    cases done;exact .withArray (allocated arr)

def execute (p : Program) : Option World := do
  guard (StringPattern.charRange p.subject && p.subject.length ≤ 192 && !p.operations.isEmpty)
  let (f,h) ← prepare p.subject p.entries
  run f h p.operations

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ f h out, Prepared p.subject p.entries f h ∧ Runs f h p.operations out

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases res : execute p with
  | none => rw [res] at ok;cases ok
  | some out =>
    obtain ⟨_,_,rest⟩ := Objects.Assign.bind_some_iff.mp res
    obtain ⟨⟨f,h⟩,pre,done⟩ := Objects.Assign.bind_some_iff.mp rest
    exact ⟨_,_,_,prepared pre,runs done⟩

end JsProof.Test262.StringPatternMatch

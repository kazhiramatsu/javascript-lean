import ObjectTemporalOptionOrder
import ObjectTemporalIncrement
import ObjectAssignPlan

/-!
GetDifferenceSettings, round and toString. Split the recorded order
only at the boundary between the last independent conversion and the
first cross-option validation. A program cannot supply its own order.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Observed
open Options (Field Step Group Measure ascii)
open Values (Number Text)

inductive Entry where
  | absent
  | text (x : Text)
  | natural (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Entry.value : Entry → Objects.Value
  | .absent => .undef
  | .text x => .primitive (.text x)
  | .natural n => .primitive (.number (.ofNat n))

abbrev Bag := List (Field × Entry)

def fetch (k : Field) : Bag → Option Entry
  | [] => none
  | (key,x)::xs => if k = key then some x else fetch k xs

def item (k : Field) (x : Entry) : Bool :=
  match k,x with
  | .timeZone,.absent | .relativeTo,.absent => true
  | .roundingIncrement,.natural n =>
    decide (n ≤ 1000000000) && (Increment.read (some (Number.ofNat n))).isSome
  | .largestUnit,.text v | .smallestUnit,.text v => (Options.unitName v).isSome
  | f,.text v => decide (Options.read true v f = .next)
  | _,_ => false

def independent (bag : Bag) (k : Field) := (fetch k bag).any (item k)

structure Plan where
  reads : List Field
  checks : List (Field × Group)
  deriving Repr, Lean.ToExpr

def Plan.actions (q : Plan) :=
  q.reads.map Step.get ++ q.checks.map fun ⟨key,g⟩ => Step.validate key g

def split (steps : List Step) : Plan :=
  let reads := steps.filterMap fun
    | .get k => some k
    | .validate _ _ => none
  let checks := steps.filterMap fun
    | .get _ => none
    | .validate k g => some (k,g)
  ⟨reads,checks⟩

def schedule (k : Options.Kind) (f : Family) : Option Plan := do
  let steps ← Options.readOrder k f
  let q := split steps
  guard (q.actions = steps)
  return q

variable {k : Options.Kind} {f : Family} {q : Plan}

theorem scheduled (found : schedule k f = some q) :
    Options.readOrder k f = some q.actions := by
  obtain ⟨steps,eq,ok⟩ := Assign.bind_some_iff.mp found
  obtain ⟨_,passed,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  by_cases yes : (split steps).actions = steps
  · exact eq.trans (congrArg some yes.symm)
  · simp [guard,yes] at passed

theorem increment {n : Nat} (ok : item .roundingIncrement (.natural n) = true) :
    ∃ x, Increment.Evaluates (some (Number.ofNat n)) (some x) ∧ 1 ≤ x ∧ x ≤ 1000000000 := by
  simp only [item,Bool.and_eq_true] at ok
  obtain ⟨_,ready⟩ := ok
  cases read : Increment.read (some (Number.ofNat n)) with
  | none => rw [read] at ready; cases ready
  | some x => exact ⟨x,Increment.read_iff.mp read,Increment.within read⟩

end JsProof.Objects.Temporal.Observed

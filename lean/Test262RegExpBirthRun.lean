import Test262RegExpBirthPair
import Test262RegExpKindInstance

/-! Existence of a complete execution. An empty observation list
still requires a legal constructor call or literal initialization. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBirth
open Objects
open RegExpModifier (Source)
open RegExpKind (initial Family)

inductive Program where
  | flags (binding : Binding) (queries : List Probe)
  | compare (a b : Binding) (same : Bool)
  | lineage (s : Source) (family : Family) (expected : Bool)
  deriving Lean.ToExpr

def flags (b : Binding) (qs : List Probe) : Option Frame := do
  let r ← declare initial b.name
  let v ← create r b
  if qs.all (probe b.name v) then some v else none

def Flagged (b : Binding) (qs : List Probe) (v : Frame) :=
  ∃ r, Declared initial b.name r ∧ Created r b v ∧ Reads b v qs

theorem flagged (ok : flags b qs = some v) : Flagged b qs v := by
  obtain ⟨r,decl,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,made,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next yes =>
    cases done
    exact ⟨r,declared decl,created made,reads (created made) yes⟩
  next => cases done

def check : Program → Bool
  | .flags b qs => (flags b qs).isSome
  | .compare a b same => (pair initial a b same).isSome
  | .lineage s family expected =>
    match RegExpKind.produce (.receiver s) with
    | none => false
    | some v => RegExpKind.query v (.instanceOf family expected)

def Verified : Program → Prop
  | .flags b qs => ∃ v, Flagged b qs v
  | .compare a b same => ∃ t, Compared initial a b same t
  | .lineage s family expected => ∃ v, RegExpKind.Produced (.receiver s) v ∧
      RegExpKind.Observed v (.instanceOf family expected)

theorem verified (ok : check p = true) : Verified p := by
  cases p with
  | flags b qs =>
    cases hit : flags b qs with
    | none => rw [check,hit] at ok;cases ok
    | some v => exact ⟨v,flagged hit⟩
  | compare a b same =>
    cases hit : pair initial a b same with
    | none => rw [check,hit] at ok;cases ok
    | some r => exact ⟨r,compared hit⟩
  | lineage s f b =>
    rw [check] at ok
    split at ok
    next => cases ok
    next v made => exact ⟨v,RegExpKind.produced made,RegExpKind.observed ok⟩

end JsProof.Test262.RegExpBirth

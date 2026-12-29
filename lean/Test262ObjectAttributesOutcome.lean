import Test262ObjectAttributesCreation

/-!
Certificates use the inexpensive side of realized. It is equivalent to the full execution with actual property lookups, assignment, deletion, enumeration, global count update and comparison. Earlier effects are retained across all three trials.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ObjectAttributes
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open ReferenceDelete (context start put read own ordinary constant)
open ReferenceFields (World get write hooks CheckedGet CheckedSet)
open AnnexProperty (allowed permit)
open AccessorCatalogue (Family realm numeric)

structure Trial where
  data : Data
  expected : Nat
  deriving Lean.ToExpr

def Trial.agrees (a : Trial) := (Number.ofNat 3).strictEqual (.ofNat a.expected)

def inspect (strict : Bool) (f : Form) (a : Trial) (h : World) : Option World := do
  let r ← measure strict f a.data h
  guard (r.count.strictEqual (.ofNat a.expected))
  pure r.after

theorem inspected {strict f a h t} (u : World) (ran : measure strict f a.data h = some (result t)) :
    inspect strict f a h = some u ↔ a.agrees = true ∧ u = t := by
  constructor
  · intro ok
    obtain ⟨r,got,ok⟩ := unpack ok
    cases Option.some.inj (got.symm.trans ran)
    obtain ⟨_,passed,ok⟩ := unpack ok
    cases ok
    exact ⟨allowed passed,rfl⟩
  · rintro ⟨passed,rfl⟩
    exact repack ran (repack (permit passed) rfl)

inductive Program where
  | fixed (rhs : Nat)
  | permanent (b : Bool) (excluded : Text)
  | hidden (limit : Nat)
  | objects (a b c : Trial)
  deriving Lean.ToExpr

def Program.sloppy : Program → Bool
  | .fixed _ | .permanent .. => true
  | _ => false

def final : Program → World
  | .fixed _ => preserved
  | .permanent .. => realm
  | .hidden _ => initialized
  | .objects a b c => afterThird a.data b.data c.data

def execute (strict : Bool) : Program → Option World
  | .fixed rhs => saved strict rhs
  | .permanent b excluded => deleted strict b excluded
  | .hidden n => hiddenCount strict n
  | .objects a b c => do
    let s ← inspect strict .literal a initial
    let t ← inspect strict .extend b s
    inspect strict .construct c t

def succeeds (strict : Bool) : Program → Bool
  | .fixed _ => !strict
  | .permanent b s => decide (strict = false ∧ b = false ∧ s ≠ ascii "number")
  | .hidden n => !(Number.ofNat 0).gt (.ofNat n)
  | .objects a b c => a.agrees && (b.agrees && c.agrees)

theorem no_target (strict : Bool) (n : Nat) :
    hiddenCount strict n = (do
      guard (!(Number.ofNat 0).gt (.ofNat n))
      pure initialized) := by
  cases strict <;> rfl

theorem realized {strict p h} :
    execute strict p = some h ↔ succeeds strict p = true ∧ h = final p := by
  cases p with
  | fixed rhs =>
    cases strict with
    | false =>
      rw [execute,(saved_both rhs).1]
      constructor
      · intro eq; cases eq; exact ⟨rfl,rfl⟩
      · rintro ⟨_,rfl⟩; rfl
    | true =>
      rw [execute,(saved_both rhs).2]
      constructor
      · intro eq; cases eq
      · rintro ⟨bad,_⟩; cases bad
  | permanent b s =>
    rw [execute,deleted_iff,succeeds,decide_eq_true_eq]
    exact ⟨fun ⟨a,b,c,d⟩ => ⟨⟨a,b,c⟩,d⟩,fun ⟨⟨a,b,c⟩,d⟩ => ⟨a,b,c,d⟩⟩
  | hidden n =>
    rw [execute,no_target]
    constructor
    · intro ok
      obtain ⟨_,passed,ok⟩ := unpack ok
      cases ok
      exact ⟨allowed passed,rfl⟩
    · rintro ⟨passed,rfl⟩
      exact repack (permit passed) rfl
  | objects a b c =>
    have one := @inspected strict .literal a initial (afterFirst a.data)
    have two := @inspected strict .extend b (afterFirst a.data) (afterSecond a.data b.data)
    have endStep := @inspected strict .construct c (afterSecond a.data b.data)
      (afterThird a.data b.data c.data)
    rw [succeeds,Bool.and_eq_true,Bool.and_eq_true]
    constructor
    · intro ok
      obtain ⟨s,first,ok⟩ := unpack ok
      obtain ⟨pass₁,rfl⟩ := (one s (literal_run ..)).mp first
      obtain ⟨t,second,ok⟩ := unpack ok
      obtain ⟨pass₂,rfl⟩ := (two t (extend_run ..)).mp second
      obtain ⟨pass₃,finished⟩ := (endStep h (construct_run ..)).mp ok
      exact ⟨⟨pass₁,pass₂,pass₃⟩,finished⟩
    · rintro ⟨⟨pass₁,pass₂,pass₃⟩,rfl⟩
      exact repack ((one _ (literal_run ..)).mpr ⟨pass₁,rfl⟩)
        (repack ((two _ (extend_run ..)).mpr ⟨pass₂,rfl⟩)
          ((endStep _ (construct_run ..)).mpr ⟨pass₃,rfl⟩))

theorem three_visits (strict : Bool) (a b c : Data) :
    Measured strict .literal a initial (result (afterFirst a)) ∧
    Measured strict .extend b (afterFirst a) (result (afterSecond a b)) ∧
    Measured strict .construct c (afterSecond a b) (result (afterThird a b c)) :=
  ⟨measure_sound (literal_run ..),measure_sound (extend_run ..),measure_sound (construct_run ..)⟩

end JsProof.Test262.ObjectAttributes

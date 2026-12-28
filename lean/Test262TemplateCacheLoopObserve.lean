import Test262TemplateCacheLoopEval

/-!
Read the final array's observed indices via the ordinary Get rules.
All pushes, including aliasing between iterations, must be reflected in
the actual length and indexed slots before checking source assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCacheLoop
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (Code Env Arg closure allocated invoke Called invoke_iff)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)

def read (h : Store) (k : Key) := ArrowBindings.property h (.object target) k
def ReadValue (h : Store) (k : Key) (v : V) :=
  Get FunctionNew.deny h target k (.object target) h.nodes.length (.normal v,h)

theorem read_iff : read h k = some v ↔ ReadValue h k v :=
  ⟨ArrowBindings.property_observed,fun ok => ArrowBindings.property_iff.mpr ⟨_,ok⟩⟩

def slots (h : Store) : Nat → List ObjectId → Bool
  | _,[] => true
  | i,j::js => decide (read h (indexKey i) = some (.object j)) && slots h (i+1) js

inductive Holds (h : Store) : Nat → List ObjectId → Prop where
  | endSlots : Holds h n []
  | next : ReadValue h (indexKey i) (.object j) → Holds h (i+1) js → Holds h i (j::js)

theorem slots_iff : slots h n js = true ↔ Holds h n js := by
  constructor
  · intro hit
    induction js generalizing n with
    | nil => exact .endSlots
    | cons j js ih =>
      rw [slots,Bool.and_eq_true,decide_eq_true_eq,read_iff] at hit
      exact .next hit.1 (ih hit.2)
  · intro found
    induction found with
    | endSlots => rfl
    | next hit _ rest =>
      rw [slots,Bool.and_eq_true,decide_eq_true_eq,read_iff]
      exact ⟨hit,rest⟩

inductive Probe where
  | length (n : Nat)
  | compare (i j : Nat) (same : Bool)
  deriving Lean.ToExpr, Repr

def test (h : Store) : Probe → Option Unit
  | .length n => do
    let x ← read h lengthKey
    guard (Test262.Properties.same x (num n))
  | .compare i j same => do
    let x ← read h (indexKey i)
    let y ← read h (indexKey j)
    guard (Test262.Properties.same x y = same)

inductive Observed (h : Store) : Probe → Prop where
  | length : ReadValue h lengthKey (num n) → Observed h (.length n)
  | pair : ReadValue h (indexKey i) x → ReadValue h (indexKey j) y →
      Test262.Properties.same x y = same → Observed h (.compare i j same)

theorem test_iff : test h q = some () ↔ Observed h q := by
  constructor
  · intro ok
    cases q with
    | length n =>
      obtain ⟨_,read,ok⟩ := unpack ok
      rw [(Test262.Properties.same_iff ..).mp (allowed ok)] at read
      exact .length (read_iff.mp read)
    | compare i j same =>
      obtain ⟨_,a,ok⟩ := unpack ok
      obtain ⟨_,b,ok⟩ := unpack ok
      exact .pair (read_iff.mp a) (read_iff.mp b) (allowed ok)
  · intro hit
    cases hit with
    | length read =>
      exact repack (read_iff.mpr read) (permit ((Test262.Properties.same_iff ..).mpr rfl))
    | pair a b same =>
      exact repack (read_iff.mpr a) (repack (read_iff.mpr b) (permit same))

def each (h : Store) : List Probe → Bool
  | [] => true
  | q::qs => decide (test h q = some ()) && each h qs

theorem each_iff : each h qs = true ↔ ∀ q ∈ qs, Observed h q := by
  induction qs with
  | nil => exact ⟨fun _ _ bad => (by cases bad),fun _ => rfl⟩
  | cons q qs ih =>
    rw [each,Bool.and_eq_true,decide_eq_true_eq,test_iff,ih]
    constructor
    · rintro ⟨first,rest⟩ x member
      cases member with
      | head => exact first
      | tail _ found => exact rest x found
    · intro ok
      exact ⟨ok _ (.head _),fun x hit => ok x (.tail _ hit)⟩

def inspect (h : Store) (xs : List ObjectId) (qs : List Probe) :=
  !qs.isEmpty && decide (read h lengthKey = some (num xs.length)) &&
    slots h 0 xs && each h qs

structure Seen (h : Store) (xs : List ObjectId) (qs : List Probe) : Prop where
  nonempty : qs ≠ []
  length : ReadValue h lengthKey (num xs.length)
  captures : Holds h 0 xs
  assertions : ∀ q ∈ qs, Observed h q

theorem inspect_iff : inspect h xs qs = true ↔ Seen h xs qs := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq,read_iff,slots_iff,each_iff]
  constructor
  · rintro ⟨⟨⟨nonempty,len⟩,captures⟩,checks⟩
    exact ⟨fun nil => (by rw [nil] at nonempty; cases nonempty),len,captures,checks⟩
  · intro ok
    refine ⟨⟨⟨?_,ok.length⟩,ok.captures⟩,ok.assertions⟩
    cases eq : qs with
    | nil => exact False.elim (ok.nonempty eq)
    | cons => rfl

def two (r : Row) := [r.1.tagArgs.pointer,r.2.tagArgs.pointer]
def four (rs : Row × Row) := two rs.1 ++ two rs.2

end JsProof.Test262.TemplateCacheLoop

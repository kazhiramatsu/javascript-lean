import Test262BufferLimitRequest

/-!
Required and sufficient host answers. A known refusal is distinct from missing host information.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferLimit
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Build


def need (h : Host) (p : Program) (x : Amount) :=
  h p.shared (p.length x) (p.limit x)

def refused (p : Program) (x : Amount) : Step Fresh :=
  (.error .range,reached p x)

theorem assertion_iff (p : Program) (x : Amount) (h : Host) (out : Step Fresh) :
    BufferBuild.Executed h (p.case x) out ↔ need h p x = some false ∧ out = refused p x := by
  rw [BufferBuild.Executed,Program.case]
  dsimp only
  rw [← create_iff,response]
  unfold need
  generalize h p.shared (p.length x) (p.limit x) = answer
  cases answer with
  | none =>
    constructor
    · rintro ⟨done,_⟩; cases done
    · rintro ⟨no,_⟩; cases no
  | some b =>
    cases b with
    | true =>
      constructor
      · rintro ⟨done,ok⟩; cases done; cases ok
      · rintro ⟨no,_⟩; cases no
    | false =>
      constructor
      · rintro ⟨done,_⟩; cases done; exact ⟨rfl,rfl⟩
      · rintro ⟨_,rfl⟩; exact ⟨rfl,rfl⟩

def Output (p : Program) := [refused p .seven,refused p .largest]

def Necessary (p : Program) (h : Host) :=
  need h p .seven = some false ∧ need h p .largest = some false

theorem pass_iff (h : Host) (p : Program) (out : List (Step Fresh)) :
    BufferBuild.Checked h p.tests out ↔ Necessary p h ∧ out = Output p := by
  unfold Program.tests
  constructor
  · intro done
    cases done with
    | next head tail =>
      cases tail with
      | next second empty =>
        cases empty
        obtain ⟨a,rfl⟩ := (assertion_iff ..).mp head
        obtain ⟨b,rfl⟩ := (assertion_iff ..).mp second
        exact ⟨⟨a,b⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact .next ((assertion_iff ..).mpr ⟨a,rfl⟩)
      (.next ((assertion_iff ..).mpr ⟨b,rfl⟩) .nil)

theorem success_iff (p : Program) (x : Amount) (h : Host) :
    Created h (p.request x) (.ok (fresh p x),reached p x) ↔ need h p x = some true := by
  rw [← create_iff,response,need]
  generalize h p.shared (p.length x) (p.limit x) = answer
  cases answer with
  | none => constructor <;> intro no <;> cases no
  | some b =>
    cases b with
    | false => constructor <;> intro no <;> cases no
    | true => exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem unknown (p : Program) (x : Amount) (h : Host)
    (missing : need h p x = none) : create h (p.request x) = none := by
  rw [response]
  unfold need at missing
  rw [missing]

/-- An abstract capacity oracle. A fixed buffer requests its data block.
A resizable buffer also checks maxByteLength feasibility. A growable
shared buffer additionally requires the eight-byte length block. -/
structure Capacity where
  data : Bool → Nat → Bool
  possible : Nat → Bool

inductive Resource where
  | bytes (shared : Bool) (count : Nat)
  | feasible (count : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def resources : Bool → Nat → Option Nat → List Resource
  | s,n,none => [.bytes s n]
  | false,n,some m => [.bytes false n,.feasible m]
  | true,_,some m => [.bytes true m,.bytes true 8]

def Capacity.allows (policy : Capacity) : Resource → Bool
  | .bytes s n => policy.data s n
  | .feasible n => policy.possible n

def Capacity.host (policy : Capacity) : Host :=
  fun s n m => some ((resources s n m).all policy.allows)

def Capacity.limit (n : Nat) : Capacity := ⟨fun _ m => decide (m ≤ n),fun m => decide (m ≤ n)⟩

theorem Capacity.accepts (policy : Capacity) (p : Program) (x : Amount) :
    Created policy.host (p.request x) (.ok (fresh p x),reached p x) ↔
      ∀ r ∈ resources p.shared (p.length x) (p.limit x), policy.allows r = true := by
  rw [success_iff]
  exact ⟨fun yes => (checked_all _ _).mp (Option.some.inj yes),
    fun ok => congrArg some ((checked_all _ _).mpr ok)⟩

theorem Capacity.threshold (n : Nat) (p : Program) (x : Amount) :
    need (Capacity.limit n).host p x = some (decide (x.value ≤ n)) := by
  have small : 8 ≤ x.value := by cases x <;> decide
  obtain ⟨s,opt⟩ := p
  cases opt with
  | false =>
    change some (decide (x.value ≤ n) && true) = _
    rw [Bool.and_true]
  | true =>
    cases s with
    | false =>
      change some (decide (0 ≤ n) && (decide (x.value ≤ n) && true)) = _
      rw [decide_eq_true (Nat.zero_le n),Bool.true_and,Bool.and_true]
    | true =>
      change some (decide (x.value ≤ n) && (decide (8 ≤ n) && true)) = _
      by_cases ok : x.value ≤ n
      · rw [decide_eq_true ok,decide_eq_true (Nat.le_trans small ok)]
        rfl
      · rw [decide_eq_false ok]
        rfl

theorem Capacity.caught_iff (n : Nat) (p : Program) :
    BufferBuild.Checked (Capacity.limit n).host p.tests (Output p) ↔ n < Amount.seven.value := by
  rw [pass_iff,Necessary,threshold,threshold]
  have order : Amount.seven.value ≤ Amount.largest.value := by decide
  constructor
  · rintro ⟨⟨first,_⟩,_⟩
    exact Nat.lt_of_not_ge (of_decide_eq_false (Option.some.inj first))
  · intro small
    exact ⟨⟨congrArg some (decide_eq_false (Nat.not_le_of_lt small)),
      congrArg some (decide_eq_false (Nat.not_le_of_lt (Nat.lt_of_lt_of_le small order)))⟩,rfl⟩

end JsProof.Test262.BufferLimit

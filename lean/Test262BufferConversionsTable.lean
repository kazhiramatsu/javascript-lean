import Test262BufferConversionsReject
import Test262Source

/-!
The table has at least four entries, so each index used in the abrupt-completion loop has a successful partner. Larger loop schedules are proved by universal quantification over the checked table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferConversions
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock

inductive Heading where
  | direct | fractions | negatives | coerced | nan | clamped
  deriving Repr, DecidableEq, Lean.ToExpr

structure Entry where
  heading : Option Heading
  row : Row
  powerNote : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  family : Family
  rows : List Entry
  deriving Repr, DecidableEq, Lean.ToExpr

def allowed (f : Family) (e : Entry) := (resolve f e.row).isSome

abbrev Within (p : Program) : Prop := 4 ≤ p.rows.length ∧ p.rows.length < 2^32

def sized (p : Program) := decide (4 ≤ p.rows.length ∧ p.rows.length < 2^32)

def check (p : Program) := sized p && p.rows.all (allowed p.family)

inductive Rows (f : Family) : List Entry → Prop where
  | nil : Rows f []
  | cons : ResolvedBy f e.row a → Rows f tail → Rows f (e::tail)

theorem allowed_iff (f : Family) (e : Entry) :
    allowed f e = true ↔ ∃ a, ResolvedBy f e.row a := by
  constructor
  · intro ok
    rw [allowed] at ok
    cases hit : resolve f e.row with
    | none => rw [hit] at ok; cases ok
    | some a => exact ⟨a,resolve_iff.mp hit⟩
  · rintro ⟨a,done⟩
    rw [allowed,resolve_iff.mpr done]
    rfl

theorem rows_iff : xs.all (allowed f) = true ↔ Rows f xs := by
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,allowed_iff,ih]
    constructor
    · rintro ⟨⟨a,ok⟩,rest⟩
      exact .cons ok rest
    · intro ok
      cases ok with
      | cons row tail => exact ⟨⟨_,row⟩,tail⟩

theorem Rows.at_entry (ok : Rows f xs) (mem : e ∈ xs) : ∃ a, ResolvedBy f e.row a := by
  exact (allowed_iff _ _).mp ((checked_all _ _).mp (rows_iff.mpr ok) e mem)

theorem Rows.at_index (ok : Rows f xs) (i : Nat) (bound : i < xs.length) :
    ∃ a, ResolvedBy f (xs[i]).row a := ok.at_entry (List.getElem_mem bound)

theorem Rows.partner (ok : Rows .slice xs) (size : 4 ≤ xs.length) {i : Nat} (below : i < 4) :
    ∃ h : i % xs.length < xs.length, xs[i % xs.length] ∈ xs ∧
      ∃ a, ResolvedBy .slice (xs[i % xs.length]).row a := by
  have inside := Nat.lt_of_lt_of_le below size
  rw [Nat.mod_eq_of_lt inside]
  exact ⟨inside,List.getElem_mem inside,ok.at_index _ inside⟩

theorem check_iff (p : Program) :
    check p = true ↔ Within p ∧ Rows p.family p.rows := by
  rw [check,Bool.and_eq_true,sized,decide_eq_true_eq,rows_iff]

/-- A replay packet can prove each row in a separate kernel equality. -/
structure Sheet (f : Family) where
  entries : List Entry
  accepted : Rows f entries

def empty (f : Family) : Sheet f := ⟨[],.nil⟩

def prepend (f : Family) (e : Entry) (valid : allowed f e = true) (s : Sheet f) : Sheet f :=
  ⟨e::s.entries,by
    obtain ⟨_,ok⟩ := (allowed_iff _ _).mp valid
    exact .cons ok s.accepted⟩

structure Packet where
  family : Family
  sheet : Sheet family

def Packet.program (p : Packet) : Program := ⟨p.family,p.sheet.entries⟩

theorem Packet.checked (p : Packet) (safe : sized p.program = true) : check p.program = true :=
  (check_iff _).mpr ⟨of_decide_eq_true safe,p.sheet.accepted⟩

def transferForms : List Form := [.value,.fallback,.exotic]

def sliceForms : List (Form × Form) :=
  [(.value,.value),(.fallback,.value),(.fallback,.fallback),(.fallback,.exotic),(.exotic,.exotic)]

def padded (e : Entry) : Bool :=
  match e.row.raw with
  | .nil | .flag _ => false
  | _ => true

def Program.nChecks (p : Program) :=
  let n := p.rows.length
  let k := (p.rows.filter padded).length
  match p.family with
  | .transfer =>
    2 + n + k + n * transferForms.length * 2 + 7 + 4 + 7 * transferForms.length * 2 + 4
  | .slice =>
    2 + n*n*3 + k*k*3 + n*n*sliceForms.length*4 + 4*4 + 4

end JsProof.Test262.BufferConversions

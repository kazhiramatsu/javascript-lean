import Test262MathGatherMath
import ObjectArrayCreate
import ObjectArrayWrite

/-!
The first two loop phases overwrite index 1−i. The next three retain k and l across iterations. Each new row is obtained by the actual indexed array write, including extension from one to two and then three slots. Every indexed assertion argument is then read back.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathNaN
open JsProof.Values JsProof.Objects
open MathGather (values)

abbrev Row := Number × Number
abbrev Vector := List Number

inductive Phase where
  | ab | ba | abc | bac | bca
  deriving Repr, DecidableEq, Lean.ToExpr

def Phase.pivot : Phase → Nat
  | .ab | .abc => 0
  | .ba | .bac => 1
  | .bca => 2

def Phase.row : Phase → Row → Vector
  | .ab,p => [.nan,p.1]
  | .ba,p => [p.1,.nan]
  | .abc,p => [.nan,p.1,p.2]
  | .bac,p => [p.1,.nan,p.2]
  | .bca,p => [p.1,p.2,.nan]

def Phase.pair : Phase → Bool
  | .ab | .ba => true
  | _ => false

def positions (i k l : Nat) : Nat × Nat :=
  if i = 1 then (0,l) else if i = 2 then (k,1) else (k,l)

def labels (p : Phase) :=
  match p with
  | .ab | .ba => (1-p.pivot,0)
  | .abc => positions p.pivot 1 2
  | .bac => positions p.pivot 1 2
  | .bca => positions p.pivot 0 2

theorem carries :
    positions 0 1 2 = (1,2) ∧ positions 1 1 2 = (0,2) ∧ positions 2 0 2 = (0,1) :=
  ⟨rfl,rfl,rfl⟩

theorem pivot_unchanged (p : Phase) :
    p.pivot ≠ (labels p).1 ∧ (p.pair = false →
      p.pivot ≠ (labels p).2 ∧ (labels p).1 ≠ (labels p).2) := by
  cases p <;> decide

def array (xs : Vector) :=
  Arrays.build (some 0) xs.length ((values xs).map some)

theorem empty : Arrays.construct (some 0) [] = some (array []) := rfl

def Put (xs : Vector) (i : Nat) (n : Number) (ys : Vector) :=
  Arrays.writeElement (array xs) xs.length true (Assign.indexKey i)
    (.primitive (.number n)) = (true,array ys)

def Own (xs : Vector) (i : Nat) (n : Number) :=
  (array xs).own (Assign.indexKey i) = some (.fresh (.primitive (.number n)))

def Reads (xs : Vector) := ∀ i, ∀ h : i < xs.length, Own xs i xs[i]

def Updated (p : Phase) (xs : Vector) (r : Row) (ys : Vector) : Prop :=
  if p.pair then Put xs (labels p).1 r.1 ys
  else ∃ zs, Put xs (labels p).1 r.1 zs ∧ Put zs (labels p).2 r.2 ys

inductive Ready : Phase → Vector → Prop
  | first : Ready .ab [.nan]
  | third : Ready .abc [.nan,.nan]
  | full : Ready p (p.row v)

theorem step (ok : Ready p xs) (r : Row) : Updated p xs r (p.row r) := by
  cases ok with
  | first => rfl
  | third => exact ⟨[.nan,r.1],rfl,rfl⟩
  | full =>
    rename_i v
    cases p with
    | ab | ba => rfl
    | abc => exact ⟨[.nan,r.1,v.2],rfl,rfl⟩
    | bac => exact ⟨[r.1,.nan,v.2],rfl,rfl⟩
    | bca => exact ⟨[r.1,v.2,.nan],rfl,rfl⟩

theorem row_read (p : Phase) (r : Row) : Reads (p.row r) := by
  intro i h
  cases i with
  | zero => cases p <;> rfl
  | succ i =>
    cases i with
    | zero => cases p <;> rfl
    | succ i =>
      cases i with
      | zero =>
        cases p with
        | ab | ba => exact False.elim (Nat.lt_irrefl _ h)
        | _ => rfl
      | succ i =>
        have bound : (p.row r).length ≤ 3 := by
          cases p <;> simp only [Phase.row,List.length_cons,List.length_nil] <;> decide
        exact False.elim (Nat.not_lt_of_ge (Nat.le_trans bound (Nat.le_add_left 3 i)) h)

theorem row_has (p : Phase) (r : Row) : Number.nan ∈ p.row r := by
  cases p with
  | ab | abc => exact .head _
  | ba | bac => exact .tail _ (.head _)
  | bca => exact .tail _ (.tail _ (.head _))

end JsProof.Test262.MathNaN

import Test262ForInResizeIndices

/-!
A fresh empty accumulator is created for every constructor.
The text comparison examines the entire result. An incorrect order
yields an observable first failure, even if later orders are correct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInResize
open JsProof.Objects.TypedArrays (Element View Witness)
open JsProof.Values (Text)
open GeneratorMeta (ascii)
open ForOf.Resize (constructors)


/-- A one-unit digit string. Only indices 0, 1 and 2 reach this
conversion, as shown by decimal below. -/
def digit (i : Nat) : Text := [48+i]

theorem decimal {p e ks i} (ok : Valid p)
    (a : Allowed (record p e) ks) (key : i ∈ ks) :
    i < 3 ∧ digit i = ascii (toString i) := by
  have z := ((allowed_iff ok e ks).mp a).2 i |>.mp key
  rw [List.mem_cons,List.mem_cons,List.mem_singleton] at z
  rcases z with rfl | rfl | rfl <;> exact ⟨by decide,rfl⟩

def output : List Nat → Text
  | [] => []
  | i::is => digit i ++ output is

def accumulate : Text → List Nat → Text
  | s,[] => s
  | s,i::is => accumulate (s ++ digit i) is

theorem concatenate (ks : List Nat) (s : Text) :
    accumulate s ks = s ++ output ks := by
  induction ks generalizing s with
  | nil => exact (List.append_nil s).symm
  | cons i is ih =>
    rw [accumulate,ih,output,List.append_assoc]

theorem output_injective {xs ys} (eq : output xs = output ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons _ _ => cases eq
  | cons x xs ih =>
    cases ys with
    | nil => cases eq
    | cons y ys =>
      change (48 + x) :: output xs = (48 + y) :: output ys at eq
      have parts := List.cons.inj eq
      rw [Nat.add_left_cancel parts.1,ih parts.2]

theorem accepted_iff {p} (ok : Valid p) (ks : List Nat) :
    accumulate [] ks = p.expected ↔ ks = [0,1,2] := by
  rw [concatenate,List.nil_append,ok.goal]
  change output ks = output [0,1,2] ↔ ks = [0,1,2]
  exact ⟨output_injective,fun eq => congrArg output eq⟩

inductive Ending where
  | passed (count : Nat)
  | failed (prior : Nat) (actual : Text)
  deriving Repr, DecidableEq

def Ending.next : Ending → Ending
  | .passed n => .passed (n+1)
  | .failed n t => .failed (n+1) t

/-- The first failed assertion exits the outer loop immediately.
Its index counts the preceding successful assertions. -/
def run (p : Program) : List (List Nat) → Ending
  | [] => .passed 0
  | ks::rest =>
    let keys := accumulate [] ks
    if keys = p.expected then (run p rest).next else .failed 0 keys

theorem first_failure (p : Program) {bad}
    (different : accumulate [] bad ≠ p.expected)
    (prior rest : List (List Nat)) (passed : ∀ ks ∈ prior, accumulate [] ks = p.expected) :
    run p (prior ++ bad :: rest) = .failed prior.length (accumulate [] bad) := by
  induction prior with
  | nil =>
    change run p (bad :: rest) = _
    rw [run]
    exact ite_eq_right different
  | cons k ks ih =>
    rw [List.cons_append,run]
    dsimp only
    rw [ite_eq_left (passed _ (.head _)),ih (fun x hx => passed _ (.tail _ hx))]
    rfl

end JsProof.Test262.ForInResize

import ObjectStringCasePoints
import ObjectStringCaseContext

/-! ECMA-262 (2025) §§22.1.3.28 and 22.1.3.30 with the full Unicode
default mappings. Every position sees the input, even if a preceding
character maps to more than one output code point. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Casing
open Values (Text)

def scan (d : Direction) (before : Points) : Points → Points
  | [] => []
  | c :: cs => point d before c cs ++ scan d (c :: before) cs

inductive Converted (d : Direction) : Points → Points → Points → Prop
  | done : Converted d before [] []
  | next : Point d before c cs span → Converted d (c :: before) cs out →
      Converted d before (c :: cs) (span ++ out)

def transform (d : Direction) (s : Text) := units (scan d [] (decode s))

def Transformed (d : Direction) (s t : Text) :=
  ∃ input output, Decoded s input ∧ Converted d [] input output ∧ t = units output

variable {d : Direction} {before xs ys : Points} {s t : Text}

theorem Converted.exact (ok : Converted d before xs ys) : scan d before xs = ys := by
  induction ok with
  | done => rfl
  | next mapping _ ih => rw [scan,point_iff.mpr mapping,ih]

theorem scanned (d : Direction) (before xs : Points) :
    Converted d before xs (scan d before xs) := by
  induction xs generalizing before with
  | nil => exact .done
  | cons c cs ih => exact .next (point_iff.mp rfl) (ih _)

theorem scan_iff : scan d before xs = ys ↔ Converted d before xs ys :=
  ⟨fun eq => eq ▸ scanned d before xs,Converted.exact⟩

theorem transform_iff : transform d s = t ↔ Transformed d s t := by
  constructor
  · intro ok
    exact ⟨_,_,decoded s,scanned d [] _,ok.symm⟩
  · rintro ⟨xs,ys,dec,step,rfl⟩
    rw [transform,dec.exact,step.exact]

theorem Transformed.unique (first : Transformed d s t) (second : Transformed d s u) :
    t = u := (transform_iff.mpr first).symm.trans (transform_iff.mpr second)

theorem bounded_append (left : Bounded xs) (right : Bounded ys) : Bounded (xs ++ ys) := by
  induction xs with
  | nil => exact right
  | cons _ _ ih =>
    rw [bounded_cons] at left
    exact (bounded_cons ..).mpr ⟨left.1,ih left.2⟩

theorem scan_bounded (d : Direction) (before : Points) (valid : Bounded xs) :
    Bounded (scan d before xs) := by
  induction xs generalizing before with
  | nil => exact valid
  | cons _ _ ih =>
    rw [bounded_cons] at valid
    exact bounded_append (point_bounded valid.1) (ih _ valid.2)

theorem Transformed.valid (ok : Transformed d s t) (good : Text.Valid s) : Text.Valid t := by
  rw [← transform_iff.mpr ok]
  exact units_valid (scan_bounded _ _ ((decoded s).bounded good))

theorem past (d : Direction) (before start rest : Points) :
    ∃ outputs, scan d before (start ++ rest) =
      outputs ++ scan d (start.reverse ++ before) rest := by
  induction start generalizing before with
  | nil => exact ⟨[],rfl⟩
  | cons c start ih =>
    obtain ⟨middle,eq⟩ := ih (c :: before)
    refine ⟨point d before c (start ++ rest) ++ middle,?_⟩
    rw [List.cons_append,scan,eq,List.reverse_cons,List.append_assoc,
      List.append_assoc,List.singleton_append]

theorem position (d : Direction) (left : Points) (c : Nat) (right : Points) :
    ∃ prior, scan d [] (left ++ c :: right) =
      prior ++ (point d left.reverse c right ++ scan d (c :: left.reverse) right) := by
  obtain ⟨prior,hit⟩ := past d [] left (c :: right)
  rw [List.append_nil,scan] at hit
  exact ⟨prior,hit⟩

end JsProof.Objects.Strings.Casing

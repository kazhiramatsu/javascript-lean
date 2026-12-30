import ObjectIntlCaseMapping
import ObjectStringLocaleCase

/-!
Implementation-dependent TransformCase for a single explicit locale.
The reference is Unicode 17. Only a pointwise agreement premise
on the actual calls relates this profile to a host.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Strings.SpecialCase
open Casing (Direction Points Decoded Bounded decode units decoded)
open Values (Text)

def scan (l : Language) (d : Direction) (before : Points) : Points → Points
  | [] => []
  | x::xs => convert l d before x xs ++ scan l d (x::before) xs

inductive Changed (l : Language) (d : Direction) : Points → Points → Points → Prop where
  | done : Changed l d before [] []
  | step : Applied l d before x xs span → Changed l d (x::before) xs rest →
      Changed l d before (x::xs) (span ++ rest)

def transform (l : Language) (d : Direction) (s : Text) := units (scan l d [] (decode s))
def Transformed (l : Language) (d : Direction) (s u : Text) :=
  ∃ input output, Decoded s input ∧ Changed l d [] input output ∧ units output = u

variable {l : Language} {d : Direction} {s u v : Text} {xs ys before : Points}

theorem Changed.exact (steps : Changed l d before xs ys) : scan l d before xs = ys := by
  induction steps with
  | done => rfl
  | step change _ ih => rw [scan,applied_iff.mpr change,ih]

theorem scanned (l : Language) (d : Direction) (before xs : Points) :
    Changed l d before xs (scan l d before xs) := by
  induction xs generalizing before with
  | nil => exact .done
  | cons _ _ ih => exact .step (applied_iff.mp rfl) (ih _)

theorem transform_iff : transform l d s = u ↔ Transformed l d s u := by
  constructor
  · intro h;exact ⟨_,_,decoded s,scanned l d [] _,h⟩
  · rintro ⟨i,o,read,steps,rfl⟩
    rw [transform,read.exact,steps.exact]

theorem Transformed.unique (a : Transformed l d s u) (b : Transformed l d s v) : u = v :=
  (transform_iff.mpr a).symm.trans (transform_iff.mpr b)

theorem scan_bounded (ok : Bounded xs) : Bounded (scan l d before xs) := by
  induction xs generalizing before with
  | nil => exact ok
  | cons x xs ih =>
    rw [Casing.bounded_cons] at ok
    exact Casing.bounded_append (convert_bounded ok.1) (ih ok.2)

theorem Transformed.valid (ok : Transformed l d s u) (input : Text.Valid s) :
    Text.Valid u := by
  rw [← transform_iff.mpr ok]
  exact Casing.units_valid (scan_bounded ((decoded s).bounded input))

theorem past (l : Language) (d : Direction) (before left rest : Points) :
    ∃ output, scan l d before (left ++ rest) =
      output ++ scan l d (left.reverse ++ before) rest := by
  induction left generalizing before with
  | nil => exact ⟨[],rfl⟩
  | cons c cs ih =>
    obtain ⟨xs,hit⟩ := ih (c::before)
    refine ⟨convert l d before c (cs ++ rest) ++ xs,?_⟩
    rw [List.cons_append,scan,hit,List.reverse_cons,List.append_assoc,List.append_assoc,
      List.singleton_append]

theorem position (l : Language) (d : Direction) (left : Points) (x : Nat) (right : Points) :
    ∃ output, scan l d [] (left ++ x::right) =
      output ++ (convert l d left.reverse x right ++ scan l d (x::left.reverse) right) := by
  obtain ⟨o,seen⟩ := past l d [] left (x::right)
  rw [List.append_nil,scan] at seen
  exact ⟨o,seen⟩

theorem root_scan (d : Direction) (before xs : Points) :
    scan .undetermined d before xs = Casing.scan d before xs := by
  induction xs generalizing before with
  | nil => rfl
  | cons _ _ ih => rw [scan,Casing.scan,ih];rfl

theorem root (d : Direction) (s : Text) :
    transform .undetermined d s = Casing.transform d s := by
  rw [transform,root_scan];rfl

abbrev Engine := Language → Direction → Text → Text

def Agrees (engine : Engine) (l : Language) (d : Direction) (s : Text) :=
  engine l d s = transform l d s

theorem hosted (ok : Transformed l d s u) (engine : Engine) (agreement : Agrees engine l d s) :
    engine l d s = u := agreement.trans (transform_iff.mpr ok)

end JsProof.Objects.Strings.SpecialCase

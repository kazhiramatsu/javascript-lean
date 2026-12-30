import ObjectIntlCatalog
import Test262Reflexivity

/-!
ECMA-402 §6.6.1. Find the first delimiter, retaining both halves. The second search must start only one unit after that delimiter's opening hyphen. It catches the overlapping case -per-per-.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberUnit
open Values (Text)
open Catalogue (simple supported supported_iff)

def per : Text := [112,101,114,45]
def compound (a b : Text) := a ++ 45::(per ++ b)
def extend (c : Nat) (pair : Text × Text) := (c :: pair.1,pair.2)

def seek : Text → Option (Text × Text)
  | [] => none
  | c::rest =>
    if c = 45 ∧ rest.take 4 = per then some ([],rest.drop 4)
    else (seek rest).map (extend c)

inductive First : Text → Text → Text → Prop where
  | start : First (45::(per ++ b)) [] b
  | skip : ¬(c = 45 ∧ rest.take 4 = per) → First rest a b → First (c::rest) (c::a) b

theorem first {s a b} (yes : seek s = some (a,b)) : First s a b := by
  induction s generalizing a with
  | nil => cases yes
  | cons c cs ih =>
    rw [seek] at yes
    split at yes
    next ok =>
      cases yes
      have eq := List.take_append_drop 4 cs
      rw [ok.2] at eq
      have start : First (45::(per ++ cs.drop 4)) [] (cs.drop 4) := .start
      rw [eq,← ok.1] at start
      exact start
    next no =>
      cases old : seek cs with
      | none => rw [old] at yes; cases yes
      | some pair =>
        obtain ⟨x,y⟩ := pair
        rw [old] at yes
        cases yes
        exact .skip no (ih old)

theorem First.rebuild {s a b} (hit : First s a b) : s = compound a b := by
  induction hit with
  | start => rfl
  | skip _ _ ih => rw [ih];rfl

def clean : Text → Bool
  | [] => true
  | c::cs => decide (c = 45 → cs.headD 112 ≠ 112) && clean cs

def safe (w : Text) := clean w && decide (w.take 4 ≠ per)
theorem table : simple.all safe = true := by kernel_rfl

theorem bypass {w : Text} (ok : clean w = true) (r : Text) :
    seek (w ++ r) = (seek r).map (fun p => (w ++ p.1,p.2)) := by
  induction w with
  | nil =>
    rw [List.nil_append]
    cases seek r with
    | none => rfl
    | some p => cases p; rfl
  | cons c cs ih =>
    rw [clean,Bool.and_eq_true,decide_eq_true_eq] at ok
    have miss : ¬(c = 45 ∧ (cs ++ r).take 4 = per) := by
      rintro ⟨eq,yes⟩
      have no := ok.1 eq
      cases cs with
      | nil => exact no rfl
      | cons d ds =>
        rw [List.cons_append,List.take_succ_cons] at yes
        exact no (List.cons.inj yes).1
    rw [List.cons_append,seek,ite_eq_right miss,ih ok.2]
    cases seek r with
    | none => rfl
    | some p => cases p; rfl

theorem validParts {w : Text} (ok : w ∈ simple) :
    clean w = true ∧ w.take 4 ≠ per := by
  have yes := (Values.checked_all _ _).mp table _ ok
  rw [safe,Bool.and_eq_true,decide_eq_true_eq] at yes
  exact yes

theorem single {w : Text} (ok : w ∈ simple) : seek w = none := by
  have pass := bypass (validParts ok).1 []
  rw [List.append_nil] at pass
  exact pass

theorem divided {a b : Text} (x : a ∈ simple) (y : b ∈ simple) :
    seek (compound a b) = some (a,b) ∧ seek (per ++ b) = none := by
  constructor
  · rw [compound,bypass (validParts x).1]
    have head : seek (45::(per ++ b)) = some ([],b) := rfl
    rw [head,Option.map_some,List.append_nil]
  · have openPer : seek (per ++ b) = (((seek (45::b)).map (extend 114)).map (extend 101)).map (extend 112) := rfl
    rw [openPer,seek,ite_eq_right (fun p => (validParts y).2 p.2),single y]
    rfl

end JsProof.Objects.Intl.NumberUnit

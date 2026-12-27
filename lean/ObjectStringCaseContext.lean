import Syntax
import ObjectStringCaseChecked

/-! Unicode 17.0.0 §3.13.1 Table 3-17. Both lists have the closest
code point first. Skip every Case_Ignorable before testing Cased,
including characters that belong to both properties. The prefix
uses original code points regardless of earlier case expansions. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Casing

inductive Direction where
  | lower | upper
  deriving Repr, Lean.ToExpr, DecidableEq

def Direction.table : Direction → Table
  | .lower => unicode.lower
  | .upper => unicode.upper

theorem Direction.valid (d : Direction) : d.table.valid 0 0x110000 = true := by
  cases d with
  | lower => exact checked.1
  | upper => exact checked.2.1

def nearest : Points → Bool
  | [] => false
  | c :: cs =>
    if unicode.ignorable.contains c then nearest cs else unicode.cased.contains c

inductive Near : Points → Prop
  | first : ¬InRange unicode.ignorable c → InRange unicode.cased c → Near (c :: cs)
  | skip : InRange unicode.ignorable c → Near cs → Near (c :: cs)

variable {cs before after : Points} {d : Direction} {c : Nat}

theorem nearest_iff : nearest cs = true ↔ Near cs := by
  constructor
  · intro ok
    induction cs with
    | nil => cases ok
    | cons c cs ih =>
      rw [nearest] at ok
      split at ok
      next yes => exact .skip (ignorable_iff.mp yes) (ih ok)
      next no => exact .first (fun hit => no (ignorable_iff.mpr hit)) (cased_iff.mp ok)
  · intro proof
    induction proof with
    | first no yes =>
      rw [nearest,ite_eq_right (fun ok => no (ignorable_iff.mp ok))]
      exact cased_iff.mpr yes
    | skip yes _ ih => rw [nearest,ite_eq_left (ignorable_iff.mpr yes),ih]

def Final (before after : Points) := Near before ∧ ¬Near after

def finalSigma (before after : Points) := nearest before && !nearest after

theorem sigma_iff : finalSigma before after = true ↔ Final before after := by
  rw [finalSigma,Bool.and_eq_true,Final,nearest_iff,← nearest_iff (cs := after)]
  cases nearest after <;> simp

def special (d : Direction) (before : Points) (c : Nat) (after : Points) :=
  decide (d = .lower) && decide (c = 0x3A3) && finalSigma before after

theorem special_iff : special d before c after = true ↔
    d = .lower ∧ c = 0x3A3 ∧ Final before after := by
  rw [special,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    sigma_iff,and_assoc]

def point (d : Direction) (before : Points) (c : Nat) (after : Points) :=
  if special d before c after then [0x3C2] else d.table.read c

inductive Point : Direction → Points → Nat → Points → Points → Prop where
  | final {before after : Points} : Final before after → Point .lower before 0x3A3 after [0x3C2]
  | mapped {d : Direction} {before after : Points} {c : Nat} : ¬(d = .lower ∧ c = 0x3A3 ∧ Final before after) → Maps d.table c xs →
      Point d before c after xs

theorem point_iff : point d before c after = xs ↔ Point d before c after xs := by
  constructor
  · intro eq
    cases eq
    rw [point]
    split
    next yes =>
      obtain ⟨rfl,rfl,context⟩ := special_iff.mp yes
      exact .final context
    next no =>
      exact .mapped (fun hit => no (special_iff.mpr hit)) (present _ _ d.valid)
  · intro proof
    cases proof with
    | final ok => rw [point,ite_eq_left (special_iff.mpr ⟨rfl,rfl,ok⟩)]
    | mapped no hit =>
      rw [point,ite_eq_right (fun yes => no (special_iff.mp yes))]
      exact (read_iff d.valid).mpr hit

theorem defaultSigma (ordinary : ¬Final before after) :
    point .lower before 0x3A3 after = [0x3C3] := by
  rw [point,ite_eq_right (fun yes => ordinary (special_iff.mp yes).2.2)]
  rfl

theorem finalMapping (ok : Final before after) :
    point .lower before 0x3A3 after = [0x3C2] :=
  point_iff.mpr (.final ok)

theorem point_bounded (small : c < 0x110000) : Bounded (point d before c after) := by
  rw [point]
  split
  · exact bounded_single (by decide)
  · exact Table.bounded d.valid small

end JsProof.Objects.Strings.Casing

import Test262RegExpFoldMatrixCall

/-! The grammar below gives both dynamically constructed bodies the
same CompileAtom predicate. Restrict the raw character to a scalar
which cannot be punctuation in either pattern. The comparison text is
the head followed by the map/join result on the rest arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpFoldMatrix
open Objects
open Values (Text Number)
open RegExpSimple (Edition fold)
open RegExpRunPlus (Matches Scalars Scalar pattern subject restored allocation)
open RegExpUnicode (units)
open StringScripts (World)
open RegExpUnicodeExec (initial primitive invoke invoked Invoked)
open RegExpSteps (ops)

abbrev Safe (c : Nat) := 65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122 ∨ 128 ≤ c

def expression (brackets : Bool) (s : Text) :=
  if brackets then 91 :: (s ++ [93,43]) else s ++ [43]

inductive Parsed : Text → Nat → Prop where
  | literal : Scalar c → Safe c → Parsed (Text.encode c ++ [43]) c
  | singleton : Scalar c → Safe c → Parsed (91 :: (Text.encode c ++ [93,43])) c

structure Row where
  head : Nat
  args : Text
  note : String
  deriving Repr, Lean.ToExpr

def Row.values (r : Row) := r.head :: r.args

def folded (e : Edition) (c : Nat) (cs : Text) :=
  let target := fold e c
  decide (60 ≠ target ∧ 62 ≠ target) && cs.all (fun n => decide (fold e n = target))

def Row.check (r : Row) :=
  (decide (Safe r.head ∧ r.values.length ≤ 16) &&
    r.values.all (fun n => decide (Scalar n))) &&
    (folded .v16 r.head r.args && folded .v17 r.head r.args)

theorem each {α : Type} {xs : List α} {f : α → Bool} (ok : xs.all f = true) : ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => intro _ no; cases no
  | cons x xs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    intro u mem
    cases mem with
    | head => exact a
    | tail _ yes => exact ih b u yes

theorem validFold (ok : folded e c cs = true) : Matches e c (c :: cs) := by
  obtain ⟨neq,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,b⟩ := of_decide_eq_true neq
  have lt : fold e 60 = 60 := by cases e <;> rfl
  have gt : fold e 62 = 62 := by cases e <;> rfl
  constructor
  · intro n mem
    cases mem with
    | head => rfl
    | tail _ member => exact of_decide_eq_true (each all _ member)
  · rw [lt];exact a
  · rw [gt];exact b

structure Verified (r : Row) : Prop where
  numeric : StringCodes.Fragment (Number.ofNat r.head) .points (Text.encode r.head)
  mapped : Joined r.args (units r.args)
  size : Text.Representable (subject r.values)
  argument : subject r.values = 60 :: (Text.encode r.head ++ units r.args ++ [62])
  both : ∀ b, Parsed (expression b (Text.encode r.head)) r.head ∧
    ∀ e, Matches e r.head r.values ∧ Observed e r.head r.values

theorem verified (ok : Row.check r = true) : Verified r := by
  obtain ⟨common,editions⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨constraints,points⟩ := Bool.and_eq_true_iff.mp common
  obtain ⟨safe,small⟩ := of_decide_eq_true constraints
  have valid : Scalars r.values := fun n mem => of_decide_eq_true (each points n mem)
  have v := valid r.head (.head _)
  refine ⟨point v,joined (fun n mem => valid n (.tail _ mem)),RegExpRunPlus.size _ valid small,
    RegExpRunPlus.surrounded _,?_⟩
  intro b
  refine ⟨?_,?_⟩
  · cases b with
    | false => exact .literal v safe
    | true => exact .singleton v safe
  · intro e
    have hit : Matches e r.head r.values := by
      cases e with
      | v16 => exact validFold (Bool.and_eq_true_iff.mp editions).1
      | v17 => exact validFold (Bool.and_eq_true_iff.mp editions).2
    exact ⟨hit,observed valid small hit⟩

end JsProof.Test262.RegExpFoldMatrix

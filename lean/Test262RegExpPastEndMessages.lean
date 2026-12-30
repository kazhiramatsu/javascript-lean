import Test262RegExpPastEndPower
import Test262NumberText

/-! Every assertion constructs its diagnostic argument before calling
the harness, including successful assertions. Compute Number::toString
once per immutable array value. Prove all left-associated UTF-16
concatenations fit using a conservative per-literal bound. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpPastEnd
open Objects
open Values (Text Number)
open StringScripts (World State getter)
open RegExpExec (execKey lastKey)
open RegExpCore (Code)
open RegExpTemplate (text)
open ArraySearch (toLength truncate)

structure Pair where
  first : Text
  second : Text
  deriving Lean.ToExpr, Repr

structure Diagnostics where
  subject : Text
  failure : List Pair
  reset : List Pair
  deriving Lean.ToExpr, Repr

def Budget (x : Text) (n : Nat) := Text.Valid x ∧ x.length ≤ 1048576 * n
def limited (s : Text) := Strings.allowed s && decide (s.length ≤ 1048576)

theorem limited_ok (hit : limited x = true) : Budget x 1 := by
  obtain ⟨valid,bound⟩ := Bool.and_eq_true_iff.mp hit
  exact ⟨(Strings.allowed_iff.mp valid).1,of_decide_eq_true bound⟩

theorem Budget.add (a : Budget x m) (b : Budget y n) : Budget (x ++ y) (m+n) :=
  ⟨Text.valid_append.mpr ⟨a.1,b.1⟩,by
    rw [List.length_append,Nat.mul_add]
    exact Nat.add_le_add a.2 b.2⟩

theorem Budget.fits (a : Budget x m) (small : m ≤ 4) : Text.Representable x :=
  ⟨a.1,Nat.le_trans a.2 (Nat.le_trans (Nat.mul_le_mul_left _ small) (by decide))⟩

def Diagnostics.ok (d : Diagnostics) :=
  limited d.subject && ((d.failure.all (fun m => limited m.first && limited m.second)) &&
    (d.reset.all (fun m => limited m.first && limited m.second)))

def Good (xs : List Pair) :=
  ∀ m ∈ xs, Budget m.first 1 ∧ Budget m.second 1

theorem good {xs : List Pair}
    (hit : xs.all (fun m => limited m.first && limited m.second) = true) : Good xs := by
  induction xs with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    rw [List.all_cons] at hit
    obtain ⟨this,more⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp this
    intro y mem
    cases mem with
    | head => exact ⟨limited_ok a,limited_ok b⟩
    | tail _ ok => exact ih more y ok

structure Safe (d : Diagnostics) : Prop where
  subject : Budget d.subject 1
  failure : Good d.failure
  reset : Good d.reset

theorem safe {d : Diagnostics} (ok : d.ok = true) : Safe d := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨c,e⟩ := Bool.and_eq_true_iff.mp b
  exact ⟨limited_ok a,good c,good e⟩

def visible (n : Number) :=
  match NumberText.render n with
  | some out => limited out
  | none => false

structure Printed (d : Diagnostics) (v : Number) (out : Text) : Prop where
  spelling : NumberText.spelling v = out
  roundtrip : NumericText.toNumber out = some (NumberText.canonical v)
  number : Text.Representable out
  message : ∀ m ∈ d.failure, Text.Representable (m.first ++ d.subject) ∧
    Text.Representable ((m.first ++ d.subject) ++ m.second) ∧
    Text.Representable (((m.first ++ d.subject) ++ m.second) ++ out)
  cursor : ∀ m ∈ d.reset, Text.Representable (m.first ++ out) ∧
    Text.Representable ((m.first ++ out) ++ m.second)

theorem printed (valid : Safe d) (ok : visible v = true) : ∃ out, Printed d v out := by
  unfold visible at ok
  cases eq : NumberText.render v with
  | none => rw [eq] at ok;cases ok
  | some out =>
    rw [eq] at ok
    have size := limited_ok ok
    obtain ⟨exactText,parsed⟩ := NumberText.render_iff.mp eq
    refine ⟨out,exactText,parsed,size.fits (by decide),?_,?_⟩
    · intro m h
      obtain ⟨left,right⟩ := valid.failure m h
      have a := left.add valid.subject
      have b := a.add right
      exact ⟨a.fits (by decide),b.fits (by decide),(b.add size).fits (by decide)⟩
    · intro m h
      obtain ⟨left,right⟩ := valid.reset m h
      have a := left.add size
      exact ⟨a.fits (by decide),(a.add right).fits (by decide)⟩

end JsProof.Test262.RegExpPastEnd

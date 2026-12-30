import Test262IntlPreferenceNumeric
import ValueDomain

/-!
Compile each source call into a row in source order. The first profile
uses the mandatory hc slot. The second requires the exact optional
extension key used by the source. A disabled getter fails its gate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPreference
open Values Objects


open Intl.Preference
open Intl.Options (ascii)

inductive Operand where
  | choice (f : Form) (x : Word)
  | numeric (x : Item)
  | empty
  deriving Repr, DecidableEq, Lean.ToExpr

def Operand.input : Operand → Objects.Value
  | .choice _ x => x.value
  | .numeric x => x.value
  | .empty => .undef

def Operand.field : Operand → Intl.Preference.Field
  | .choice f _ => f.field
  | .numeric _ | .empty => .numeric

def Operand.value (x : Operand) : Option Text :=
  match x with
  | .choice _ word => some word.label
  | _ => asKeyword x.input

def Operand.check : Operand → Bool
  | .choice f x => Strings.allowed x.label && f.kind.admits x.label
  | _ => true

def Operand.Valid : Operand → Prop
  | .choice f x => x.Coerced ∧ f.kind.Valid x.label
  | .numeric x => Coerced x
  | .empty => asKeyword .undef = none

theorem Operand.checked {x : Operand} (ok : x.check = true) : x.Valid := by
  cases x with
  | choice f w =>
    rw [check,Bool.and_eq_true] at ok
    exact ⟨Word.coerced ok.1,Intl.LocaleOptions.Kind.admits_iff.mp ok.2⟩
  | numeric x => exact coerced x
  | empty => rfl

structure Row where
  arg : Operand
  tag : Intl.Preference.Tag
  site : Intl.Preference.Site
  expected : Objects.Value
  deriving Repr, DecidableEq, Lean.ToExpr

def Row.matches (r : Row) :=
  let k := r.arg.field
  let entry := match r.arg.value with
    | some t => r.tag.prior.replace k t
    | none => r.tag.prior
  decide (r.site.view k entry = r.expected)

def Row.verify (r : Row) := r.arg.check && r.matches

def Row.Ready (f : Features) (r : Row) := f.available r.arg.field = true

def Row.Holds (f : Features) (r : Row) :=
  r.arg.Valid ∧ Called f r.arg.field r.site r.tag r.arg.input r.arg.value r.expected

theorem Row.checked {f : Features} {r : Row} (ok : r.verify = true) (on : r.Ready f) :
    r.Holds f := by
  obtain ⟨conv,eq⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨Operand.checked conv,called on _ _ _ _ ?_⟩
  unfold Row.matches at eq
  unfold update
  rw [Row.Ready] at on
  rw [ite_eq_left on]
  exact of_decide_eq_true eq

def Form.sites : Form → List (Intl.Preference.Tag × Intl.Preference.Site)
  | .cycle => [(.english,.tag),(.badCycle,.tag),(.oldCycle,.tag),(.badCycle,.getter)]
  | .casing => [(.english,.tag),(.lower,.tag),(.lower,.getter)]

def choices (f : Form) (w : Word) := f.sites.map fun (t,s) =>
  let expected := match s with
    | .tag => ascii f.tag ++ w.label
    | .getter => w.label
  Row.mk (.choice f w) t s (str expected)

def booleans (pair : Item × Bool) : List Row :=
  let expected := str (ascii (if pair.2 then "en-u-kn" else "en-u-kn-false"))
  [⟨.numeric pair.1,.english,.tag,expected⟩,
   ⟨.numeric pair.1,.enabled,.tag,expected⟩,
   ⟨.numeric pair.1,.lower,.getter,flag pair.2⟩]

def Program.rows : Program → List Row
  | .choices f xs => xs.flatMap (IntlPreference.choices f)
  | .booleans xs => xs.flatMap IntlPreference.booleans
  | .missing s t v => [⟨.empty,.english,.tag,str s⟩,
      ⟨.empty,.enabled,.tag,str t⟩,⟨.empty,.lower,.getter,flag v⟩]

def Program.feature : Program → Bool
  | .choices .cycle _ => false
  | _ => true

def Program.count : Program → Nat
  | .choices .cycle _ => 20
  | .choices .casing _ => 15
  | .booleans _ => 24
  | .missing .. => 3

def Program.key : Program → Intl.Preference.Field
  | .choices f _ => f.field
  | _ => .numeric

def Program.Supported (f : Features) (p : Program) :=
  ∀ r ∈ p.rows, r.Ready f

inductive Completed (f : Features) : List Row → Prop where
  | done : Completed f []
  | step : r.Holds f → Completed f rows → Completed f (r::rows)

def Program.sorted (p : Program) := p.rows.all fun r => decide (r.arg.field = p.key)

def verify (feature : Bool) (p : Program) :=
  decide (p.feature = feature ∧ p.rows.length = p.count) && (p.sorted && p.rows.all Row.verify)

structure Passed (feature : Bool) (p : Program) : Prop where
  profile : p.feature = feature
  count : p.rows.length = p.count
  uniform : ∀ r ∈ p.rows, r.arg.field = p.key
  executes : ∀ f, p.Supported f → Completed f p.rows
  key : ∀ f, f.available p.key = true → Completed f p.rows
  present : Completed ⟨true,true⟩ p.rows

theorem completed {f : Features} {rs : List Row} (ok : rs.all Row.verify = true)
    (on : ∀ r ∈ rs, r.Ready f) : Completed f rs := by
  induction rs with
  | nil => exact .done
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .step (Row.checked ok.1 (on r (.head _))) (ih ok.2 fun y mem => on y (.tail _ mem))

theorem verified {feature p} (ok : verify feature p = true) : Passed feature p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
  have sorted : ∀ r ∈ p.rows, r.arg.field = p.key :=
    fun _ mem => of_decide_eq_true ((checked_all _ p.rows).mp ok.2.1 _ mem)
  refine ⟨ok.1.1,ok.1.2,sorted,fun _ on => completed ok.2.2 on,?_,completed ok.2.2 ?_⟩
  · intro f on
    apply completed ok.2.2
    intro r mem
    rw [Row.Ready,sorted _ mem]
    exact on
  · intro r _
    rw [Row.Ready]
    cases r.arg.field <;> rfl

theorem Program.positive (p : Program) : p.count ≠ 0 := by
  cases p with
  | choices f _ => cases f <;> exact Nat.succ_ne_zero _
  | _ => exact Nat.succ_ne_zero _

theorem Passed.completion_iff {p : Program} {feature} (h : Passed feature p) (f : Features) :
    Completed f p.rows ↔ f.available p.key = true := by
  refine ⟨?_,h.key f⟩
  intro run
  have count := h.count
  have uniform := h.uniform
  cases eq : p.rows with
  | nil =>
    rw [eq] at count
    exact False.elim (p.positive count.symm)
  | cons r rs =>
    rw [eq] at run uniform
    cases run with
    | step row _ =>
      rw [← uniform r (.head _)]
      exact row.2.recognized

theorem Passed.mandatory {p} (h : Passed false p) (f : Features) : Completed f p.rows := by
  apply h.key
  have needed := h.profile
  cases p with
  | choices k _ => cases k <;> first | rfl | cases needed
  | _ => cases needed

end JsProof.Test262.IntlPreference

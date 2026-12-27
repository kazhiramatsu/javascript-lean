import ObjectStringTrim
import ObjectStringUnicode
import ObjectStringPositionLaws

/-! ECMA-262 (2025) §§22.1.3.10 and 22.1.3.31–34. Each algorithm
performs one receiver conversion after RequireObjectCoercible. Its
output is computed on code units. This step invokes no user code. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings
open Values (Datum Text)

inductive Form where
  | trim (side : Trimming.Side)
  | isWellFormed | toWellFormed
  deriving Repr, Lean.ToExpr, DecidableEq

def Form.name : Form → String
  | .trim .start => "trimStart"
  | .trim .finish => "trimEnd"
  | .trim .both => "trim"
  | .isWellFormed => "isWellFormed"
  | .toWellFormed => "toWellFormed"

def Form.answer (m : Form) (s : Text) : Datum :=
  match m with
  | .trim side => .text (Trimming.strip side s)
  | .isWellFormed => .flag (Unicode.wellFormed s)
  | .toWellFormed => .text (Unicode.repair s)

inductive Form.Answer : Form → Text → Datum → Prop where
  | trim : Trimming.Trims side s t → Answer (.trim side) s (.text t)
  | test : (b = true ↔ Unicode.Formed s) → Answer .isWellFormed s (.flag b)
  | replace : Unicode.Repairs s t → Answer .toWellFormed s (.text t)

def Form.plan (m : Form) (receiver : Value) (_ : List Value) : Plan :=
  if nullish receiver then .typeError
  else .ask (.text receiver) fun s => .done (m.answer s)

theorem surrogate_retained {u : Nat} (surrogate : Unicode.Surrogate u) :
    Test262.NumericText.space u = false := by
  have other (n : Nat) (low : n < 0xd800) : (u == n) = false := by
    exact decide_eq_false (Nat.ne_of_gt (Nat.lt_of_lt_of_le low surrogate.1))
  have range (a b : Nat) (low : b < 0xd800) : decide (a ≤ u ∧ u ≤ b) = false :=
    decide_eq_false (fun h => Nat.not_le_of_gt (Nat.lt_of_lt_of_le low surrogate.1) h.2)
  have bom : (u == 0xfeff) = false :=
    decide_eq_false (p:=u = 0xfeff) (Nat.ne_of_lt (Nat.lt_trans surrogate.2 (by decide)))
  rw [Test262.NumericText.space,range 9 13 (by decide),other 32 (by decide),
    other 0xa0 (by decide),other 0x1680 (by decide),range 0x2000 0x200a (by decide),
    other 0x2028 (by decide),other 0x2029 (by decide),other 0x202f (by decide),
    other 0x205f (by decide),other 0x3000 (by decide),bom]
  rfl

variable {S : Type} {ops : Ops S} {h t : Heap S} {d : Datum} {es : List Event}
  {x e : Value} {s out : Text} {args : List Value} {m : Form}

theorem Form.answer_iff : m.answer s = d ↔ m.Answer s d := by
  constructor
  · rintro rfl
    cases m with
    | trim side => exact .trim (Trimming.strip_iff.mp rfl)
    | isWellFormed => exact .test Unicode.wellFormed_iff
    | toWellFormed => exact .replace (Unicode.repairs s)
  · intro ok
    cases ok with
    | trim cut => exact congrArg Datum.text (Trimming.strip_iff.mpr cut)
    | test matchForm =>
      exact congrArg Datum.flag (Bool.eq_iff_iff.mpr (Unicode.wellFormed_iff.trans matchForm.symm))
    | replace step => exact congrArg Datum.text (Unicode.repair_iff.mpr step)

theorem Form.output (same : m.Answer s (.text out)) (valid : Text.Representable s) :
    Text.Representable out := by
  cases same with
  | trim cut =>
    cases Trimming.strip_iff.mpr cut
    exact Trimming.representable _ valid
  | replace repair => exact ⟨repair.valid valid.1,repair.size ▸ valid.2⟩

theorem Form.require (m : Form) (ops : Ops S) (h : Heap S) (args : List Value) :
    (m.plan .undef args).run ops h = some ⟨.typeError,h,[]⟩ ∧
    (m.plan (.primitive .null) args).run ops h = some ⟨.typeError,h,[]⟩ := ⟨rfl,rfl⟩

theorem Form.throws (m : Form) (args : List Value) (ok : nullish x = false)
    (failed : toText ops h x = some (.throwValue e,t)) :
    (m.plan x args).run ops h = some ⟨.throwValue e,t,[.text x (.throwValue e)]⟩ := by
  rw [Form.plan,ok]
  exact (Executes.thrown (r:=.text x) (coerce_iff.mp failed)).run

theorem Form.error (m : Form) (args : List Value) (ok : nullish x = false)
    (failed : toText ops h x = some (.typeError,t)) :
    (m.plan x args).run ops h = some ⟨.typeError,t,[.text x .typeError]⟩ := by
  rw [Form.plan,ok]
  exact (Executes.failed (r:=.text x) (coerce_iff.mp failed)).run

theorem Form.normal_iff :
    (m.plan x args).run ops h = some ⟨.normal d,t,es⟩ ↔
      nullish x = false ∧ ∃ str, toText ops h x = some (.normal str,t) ∧
        Text.Representable str ∧ m.Answer str d ∧ es = [.text x (.normal str)] := by
  rw [Form.plan]
  split
  next bad =>
    refine ⟨fun ok => (by cases ok),fun yes => ?_⟩
    exact False.elim (Bool.noConfusion (bad.symm.trans yes.1))
  next good =>
    constructor
    · intro ok
      obtain ⟨str,u,rest,first,next,rfl⟩ := normal_ask_iff.mp ok
      cases next
      exact ⟨Bool.eq_false_iff.mpr good,str,first,representable first,answer_iff.mp rfl,rfl⟩
    · rintro ⟨_,str,first,_,eq,rfl⟩
      cases answer_iff.mpr eq
      exact normal_ask_iff.mpr ⟨str,t,[],first,rfl,rfl⟩

end JsProof.Objects.Strings

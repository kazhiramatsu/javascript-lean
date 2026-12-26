import Test262Assert
import Test262Syntax
import Test262Number

/-! Big-step semantics for closed assertions in a fresh Test262 Script realm.
The global names in the grammar refer to the standard, unmodified intrinsics
and the synchronous assertion bindings. No modeled expression writes state. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Positive
open Values

def Predicate.spec : Predicate → Datum → Prop
  | .isNaN, x => x = .number .nan
  | .isFinite, x =>
    ∃ n : Number, x = .number n ∧ n ≠ .nan ∧ n ≠ Number.posInfinity ∧ n ≠ Number.negInfinity
  | .isInteger, x => ∃ z, NumberOps.Exact x z
  | .isSafeInteger, x => ∃ z, NumberOps.Exact x z ∧ z.natAbs ≤ 2^53 - 1

def Predicate.apply : Predicate → Datum → Bool
  | .isNaN => NumberOps.isNaN
  | .isFinite => NumberOps.isFinite
  | .isInteger => NumberOps.isInteger
  | .isSafeInteger => NumberOps.isSafeInteger

theorem Predicate.exact (p : Predicate) (x : Datum) : p.apply x = true ↔ p.spec x := by
  cases p
  · exact NumberOps.isNaN_iff x
  · exact NumberOps.isFinite_iff x
  · exact NumberOps.isInteger_iff x
  · exact NumberOps.isSafeInteger_iff x

inductive Evaluates : Expr → Datum → Prop
  | literal (x) : Evaluates (.literal x) x.value
  | binary64 (x) : Evaluates (.binary64 x) (.number x)
  | predicate {e v p b} : Evaluates e v → (b = true ↔ Predicate.spec p v) →
      Evaluates (.number p e) (.flag b)
  | objectIs {e f x y b} : Evaluates e x → Evaluates f y → (b = true ↔ x = y) →
      Evaluates (.objectIs e f) (.flag b)
  | boolean {e v} : Evaluates e v → Evaluates (.boolean e) (.flag v.truth)
  | not {e v} : Evaluates e v → Evaluates (.not e) (.flag (!v.truth))
  | discard {e v} : Evaluates e v → Evaluates (.discard e) .undef

def Expr.eval : Expr → Datum
  | .literal x => x.value
  | .binary64 x => .number x
  | .number p e => .flag (p.apply e.eval)
  | .objectIs e f => .flag (decide (e.eval = f.eval))
  | .boolean e => .flag e.eval.truth
  | .not e => .flag (!e.eval.truth)
  | .discard _ => .undef

theorem Expr.evaluates (e : Expr) : Evaluates e e.eval := by
  induction e with
  | literal x => exact .literal x
  | binary64 x => exact .binary64 x
  | number p e ih => exact .predicate ih (p.exact _)
  | objectIs e f ie jf => exact .objectIs ie jf decide_eq_true_iff
  | boolean _ ih => exact .boolean ih
  | not _ ih => exact .not ih
  | discard _ ih => exact .discard ih

theorem Evaluates.unique {e v} (h : Evaluates e v) : e.eval = v := by
  induction h with
  | literal | binary64 => rfl
  | predicate _ h ih =>
    rw [Expr.eval, ih]
    exact congrArg Datum.flag (Bool.eq_iff_iff.mpr ((Predicate.exact _ _).trans h.symm))
  | objectIs _ _ h i j =>
    rw [Expr.eval, i, j]
    exact congrArg Datum.flag (Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans h.symm))
  | boolean _ ih | not _ ih => rw [Expr.eval, ih]
  | discard => rfl

def Statement.normal (s : Statement) : Prop :=
  ∃ x y, Evaluates s.actual x ∧ Evaluates s.expected y ∧ Harness.Returns s.relation x y

def Statement.check (s : Statement) : Bool :=
  Harness.accepts s.relation s.actual.eval s.expected.eval

theorem Statement.check_iff (s : Statement) : s.check = true ↔ s.normal := by
  rw [check, Harness.accepts_iff]
  constructor
  · exact fun h => ⟨_,_,s.actual.evaluates,s.expected.evaluates,h⟩
  · rintro ⟨_,_,hx,hy,h⟩
    rw [hx.unique, hy.unique]
    exact h

inductive Completes : List Statement → Prop
  | done : Completes []
  | step {s ss} : Statement.normal s → Completes ss → Completes (s :: ss)

theorem completes_iff (ss : List Statement) :
    ss.all Statement.check = true ↔ Completes ss := by
  induction ss with
  | nil => exact ⟨fun _ => .done, fun _ => rfl⟩
  | cons s ss ih =>
    rw [List.all_cons, Bool.and_eq_true, Statement.check_iff, ih]
    exact ⟨fun ⟨a,b⟩ => .step a b, fun h => by cases h; exact ⟨by assumption,by assumption⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts ss, LexedWith Lex.lexAll strict effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧ Completes ss

theorem pass {src header body : String} {ts : Lex.Tokens} {ss : List Statement}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Lex.lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : ss.all Statement.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,ss,lexedWith Lex.lexAll bind comment tokens strict,parsed,nonempty,(completes_iff ss).mp ok⟩

end JsProof.Test262.Positive

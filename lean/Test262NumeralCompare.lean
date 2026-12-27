import Test262NumeralRead

/-! SameValue distinguishes the sign of zero. IsStrictlyEqual treats
both zero encodings alike. Literal syntax, conversion to binary64 and
unary negation precede either observation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Numeral
open Values

def Sign.apply : Sign → Number → Number
  | .none | .plus => id
  | .minus => Number.negate

def Term.eval (strict : Bool) (t : Term) : Option Number :=
  (value strict t.raw).map t.sign.apply

def Term.Evaluates (strict : Bool) (t : Term) (x : Number) : Prop :=
  ∃ magnitude, Denotes strict t.raw magnitude ∧ t.sign.apply magnitude = x

variable {strict : Bool} {t lhs rhs : Term} {x y : Number} {k : Observation}

theorem term_iff : t.eval strict = some x ↔ t.Evaluates strict x := by
  unfold Term.eval Term.Evaluates
  constructor
  · intro h
    cases hv : value strict t.raw with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h
      exact ⟨v,value_iff.mp hv,Option.some.inj h⟩
  · rintro ⟨v,h,rfl⟩
    rw [value_iff.mpr h]
    rfl

theorem Term.Evaluates.unique (a : t.Evaluates strict x) (b : t.Evaluates strict y) : x = y :=
  Option.some.inj ((term_iff.mpr a).symm.trans (term_iff.mpr b))

theorem Term.Evaluates.sloppy (h : t.Evaluates true x) : t.Evaluates false x := by
  obtain ⟨m,a,b⟩ := h
  exact ⟨m,strict_implies_sloppy a,b⟩

def Observation.accepts : Observation → Number → Number → Bool
  | .sameValue => Number.sameValue
  | .throwIfDifferent => Number.strictEqual

def Observation.Matches : Observation → Number → Number → Prop
  | .sameValue,x,y => x = y
  | .throwIfDifferent,x,y =>
    x ≠ .nan ∧ y ≠ .nan ∧
      (x = y ∨ (x = .posZero ∧ y = .negZero) ∨ (x = .negZero ∧ y = .posZero))

theorem match_iff : k.accepts x y = true ↔ k.Matches x y := by
  cases k with
  | sameValue => exact Number.sameValue_iff x y
  | throwIfDifferent => exact Number.strictEqual_iff x y

def compare (strict : Bool) (kind : Observation) (lhs rhs : Term) : Bool :=
  match lhs.eval strict, rhs.eval strict with
  | some a,some b => kind.accepts a b
  | _,_ => false

def Compared (strict : Bool) (kind : Observation) (lhs rhs : Term) : Prop :=
  ∃ a b, lhs.Evaluates strict a ∧ rhs.Evaluates strict b ∧ kind.Matches a b

theorem compare_iff : compare strict k lhs rhs = true ↔ Compared strict k lhs rhs := by
  unfold compare Compared
  constructor
  · intro h
    split at h
    next a b ha hb => exact ⟨a,b,term_iff.mp ha,term_iff.mp hb,match_iff.mp h⟩
    next => cases h
  · rintro ⟨a,b,ha,hb,ok⟩
    rw [term_iff.mpr ha,term_iff.mpr hb]
    exact match_iff.mpr ok

theorem Compared.sloppy (h : Compared true k lhs rhs) : Compared false k lhs rhs := by
  obtain ⟨a,b,l,r,test⟩ := h
  exact ⟨a,b,l.sloppy,r.sloppy,test⟩

theorem same_vs_strict (a : lhs.Evaluates strict .posZero)
    (b : rhs.Evaluates strict .negZero) :
    Compared strict .throwIfDifferent lhs rhs ∧ ¬ Compared strict .sameValue lhs rhs := by
  refine ⟨⟨_,_,a,b,match_iff.mp (by decide)⟩,?_⟩
  rintro ⟨x,y,hx,hy,e⟩
  have eq := (a.unique hx).trans ((show x = y from e).trans (hy.unique b))
  exact (by decide : Number.posZero ≠ Number.negZero) eq

end JsProof.Test262.Numeral

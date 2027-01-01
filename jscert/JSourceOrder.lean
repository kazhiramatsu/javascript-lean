import JSourceConversions

/-! Character order is a condition on the externally supplied code
map. Numeric order is needed only on finite operands. The candidate
implementation handles infinities, signed zeros and NaN directly. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values Typed
variable {N : Type} {ext : External N} {rep : Encoding N}

def ByteOrder (ext : External N) : Prop :=
  ∀ x y : CharCode, ext.int_of_char x < ext.int_of_char y ↔ x.val < y.val

theorem byteLess (h : ByteOrder ext) (a b : Bytes) :
    inequality_test_string ext a b = decide (widen a < widen b) := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp [inequality_test_string,widen,List.nil_lt_cons,List.not_lt_nil]
  | cons x xs ih =>
    cases b with
    | nil => simp [inequality_test_string,List.not_lt_nil,widen]
    | cons y ys =>
      change _ = decide (x.val :: widen xs < y.val :: widen ys)
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,List.cons_lt_cons_iff,inequality_test_string]
      by_cases eq : x = y
      · subst y
        simp [ih ys]
      · simp [eq,mt Fin.ext eq,h x y]

structure Limits (ext : External N) (rep : Encoding N) : Prop extends Numerals ext rep where
  infinity : rep.number ext.infinity = Number.posInfinity
  minus : rep.number ext.neg_infinity = Number.negInfinity

theorem Limits.posInf (e : Limits ext rep) {n : N} :
    rep.number n = Number.posInfinity ↔ n = ext.infinity := by
  rw [← e.infinity,number_eq]

theorem Limits.negInf (e : Limits ext rep) {n : N} :
    rep.number n = Number.negInfinity ↔ n = ext.neg_infinity := by
  rw [← e.minus,number_eq]

theorem Limits.finite (e : Limits ext rep) {n : N} :
    (rep.number n).isFinite = true ↔ n ≠ ext.nan ∧ n ≠ ext.infinity ∧ n ≠ ext.neg_infinity := by
  simp only [Number.isFinite_iff,ne_eq,e.posInf,e.negInf,e.toConstants.notNumber]

/-- The range bound uses the proof carried by each finite bit magnitude.
It does not require the external less-than operation to interpret infinities. -/
theorem rankLimits (n : Number) :
    (n.rank ≤ Number.posInfinity.rank ∧ Number.negInfinity.rank ≤ n.rank) ∧
    (n.rank = Number.posInfinity.rank ↔ n = Number.posInfinity) ∧
    (n.rank = Number.negInfinity.rank ↔ n = Number.negInfinity) := by
  have inf : 0 < Binary64.infinity := by decide
  cases n with
  | nan =>
    simp only [Number.posInfinity,Number.negInfinity,Number.rank,Binary64.signedCode,
      Bool.false_eq_true,↓reduceIte,reduceCtorEq]
    simp only [iff_false]
    repeat constructor <;> omega
  | signed s m =>
    have hi := Nat.le_of_lt_succ m.isLt
    cases s <;>
      simp only [Number.posInfinity,Number.negInfinity,Number.rank,Binary64.signedCode,
        Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,Number.signed.injEq,
        Fin.ext_iff,true_and,false_and,iff_false] <;> (repeat constructor) <;> omega

def FiniteLess (ext : External N) (rep : Encoding N) : Prop :=
  ∀ x y, (rep.number x).isFinite = true → (rep.number y).isFinite = true →
    ext.lt_bool x y = decide ((rep.number x).rank < (rep.number y).rank)

def comparison : Option Bool → T
  | .none => undef
  | .some b => flag b

theorem numberLess [DecidableEq N] (e : Limits ext rep) (lt : FiniteLess ext rep) (x y : N) :
    comparison ((rep.number x).lessThan (rep.number y)) =
      rawPrim rep (inequality_test_number ext x y) := by
  rw [inequality_test_number]
  split
  · next unordered =>
    have resultNone := (Number.lessThan_none (rep.number x) (rep.number y)).mpr
      (by simpa only [e.toConstants.notNumber] using unordered)
    rw [resultNone]
    rfl
  · next ordered =>
    have nx : x ≠ ext.nan := fun h => ordered (.inl h)
    have ny : y ≠ ext.nan := fun h => ordered (.inr h)
    have resultSome := (Number.lessThan_some (rep.number x) (rep.number y)
      (decide ((rep.number x).rank < (rep.number y).rank))).mpr
        ⟨mt e.toConstants.notNumber.mp nx,mt e.toConstants.notNumber.mp ny,rfl⟩
    rw [resultSome]
    dsimp only [comparison]
    split
    · next eq => subst y; simp [rawPrim,datum,flag]
    split
    · next eq => rw [eq.1,eq.2,e.zero,e.neg_zero]; rfl
    split
    · next eq => rw [eq.1,eq.2,e.neg_zero,e.zero]; rfl
    have ax := rankLimits (rep.number x)
    have ay := rankLimits (rep.number y)
    split
    · next eq =>
      rw [eq,e.infinity,decide_eq_false (Int.not_lt.mpr ay.1.1)]
      rfl
    · next xhi =>
      split
      · next eq =>
        have different := mt ax.2.1.mp (mt e.posInf.mp xhi)
        have strict : (rep.number x).rank < Number.posInfinity.rank := by omega
        rw [eq,e.infinity,decide_eq_true strict]
        rfl
      · next yhi =>
        split
        · next eq =>
          rw [eq,e.minus,decide_eq_false (Int.not_lt.mpr ax.1.2)]
          rfl
        · next ylo =>
          split
          · next eq =>
            have different := mt ay.2.2.mp (mt e.negInf.mp ylo)
            have strict : Number.negInfinity.rank < (rep.number y).rank := by omega
            rw [eq,e.minus,decide_eq_true strict]
            rfl
          · next xlo =>
            rw [← lt x y (e.finite.mpr ⟨nx,xhi,xlo⟩) (e.finite.mpr ⟨ny,yhi,ylo⟩)]
            rfl

def NeedsParser (ext : External N) (rep : Encoding N) (x y : Prim N) : Prop :=
  match x,y with
  | .prim_string _, .prim_string _ => True
  | _, _ => Reads ext rep x ∧ Reads ext rep y

def primitiveComparison (x y : Datum) : T :=
  match x,y with
  | .text a,.text b => flag (decide (a < b))
  | _,_ => comparison ((toNum x).lessThan (toNum y))

theorem comparisonKernel (rep : Encoding N) (x y : Prim N) :
    (F.inequality_test_primitive_2 (asPrim rep x) (asPrim rep y)).val =
      primitiveComparison (datum rep x) (datum rep y) := by
  change op {} "inequality_test_primitive" [rawPrim rep x,rawPrim rep y] = _
  have map (v : Option Bool) : (v.map flag).getD undef = comparison v := by cases v <;> rfl
  simp only [op,rawPrim,T.ok,List.all_cons,List.all_nil]
  cases x <;> cases y <;> first | rfl | exact map _

theorem primitiveLess [DecidableEq N] (e : Limits ext rep) (lt : FiniteLess ext rep)
    (chars : ByteOrder ext) (x y : Prim N) (r : NeedsParser ext rep x y) :
    F.inequality_test_primitive_2 (asPrim rep x) (asPrim rep y) =
      asPrim rep (inequality_test_primitive ext x y) := by
  apply Subtype.ext
  rw [comparisonKernel]
  change _ = rawPrim rep _
  have other (a b : Prim N) (h : Reads ext rep a ∧ Reads ext rep b) :
      comparison ((toNum (datum rep a)).lessThan (toNum (datum rep b))) =
      rawPrim rep (inequality_test_number ext (convert_prim_to_number ext a)
        (convert_prim_to_number ext b)) := by
    rw [numericPrim e.toNumerals a h.1,numericPrim e.toNumerals b h.2]
    exact numberLess e lt _ _
  cases x <;> cases y <;> simp only [inequality_test_primitive]
  all_goals first
    | rw [byteLess chars]; rfl
    | exact other _ _ r

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.byteLess
#print axioms JsProof.JSCert.Source.Limits.posInf
#print axioms JsProof.JSCert.Source.Limits.negInf
#print axioms JsProof.JSCert.Source.Limits.finite
#print axioms JsProof.JSCert.Source.rankLimits
#print axioms JsProof.JSCert.Source.numberLess
#print axioms JsProof.JSCert.Source.comparisonKernel
#print axioms JsProof.JSCert.Source.primitiveLess

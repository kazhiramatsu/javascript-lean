import ValueModel
import ValueSource

/- Kernel regression goals independent of the contract checker. -/
set_option backward.match.sparseCases false

namespace JsProof.Values.Examples

def fallback : Tree Atom := .bin .coalesce (.leaf .input) (.leaf (.lit (.text [63])))
def byTruth : Tree Atom := .bin .orOp (.leaf .input) (.leaf (.lit (.text [63])))
def head : Tree Atom := .cond (.leaf (.longer 0)) (.leaf (.unit false 0)) (.leaf (.lit .undef))

theorem from_source : Source.parseAll
    "export function f(x){return x ?? '?';}\nfunction h(s){return s.length > 0 ? s[0] : undefined;}" =
    .ok [⟨"f", 0, true, "x", fallback⟩, ⟨"h", 39, false, "s", head⟩] := by rfl

theorem nullish (x : Datum) :
    Exec (concrete x) fallback (if x.nullish then (Datum.text [63]).out else x.out) := by
  apply exec_iff.mpr
  cases x <;> rfl

theorem falsy : Exec (concrete (.text [])) byTruth (Datum.text [63]).out ∧
    ¬ Exec (concrete (.text [])) byTruth (Datum.text []).out := by
  exact ⟨exec_iff.mpr rfl, fun h => by cases exec_iff.mp h⟩

theorem guarded (s : Text) : Exec (concrete (.text s)) head
    (match s with | [] => Datum.undef.out | u :: _ => (Datum.text [u]).out) := by
  apply exec_iff.mpr
  have test : (concrete (.text s)).eval (.leaf (.longer 0)) =
      (Datum.flag (decide (0 < s.length))).out := by
    change (Datum.flag ((Number.ofNat s.length).gt (Number.ofNat 0))).out = _
    rw [Number.natural_gt_bound _ (by decide : 0 < 2^53)]
  rw [head, Interpreter.eval, test]
  cases s <;> rfl

theorem surrogate : Exec (concrete (.text [0xD83D, 0xDE00])) head
    (Datum.text [0xD83D]).out := guarded _

theorem optional : Exec (concrete .null) (.leaf (.unit true 0)) Datum.undef.out ∧
    Exec (concrete .null) (.leaf (.unit false 0)) .typeError :=
  ⟨exec_iff.mpr rfl, exec_iff.mpr rfl⟩

theorem inherited (i : Nat) (s : Text) (miss : s.length ≤ i) (opt : Bool) :
    Exec (concrete (.text s)) (.leaf (.unit opt i)) (.prototype (.index i)) := by
  apply exec_iff.mpr
  simp only [Interpreter.eval, concrete, Datum.read, Text.atUnit_none.mpr miss]

theorem skip_lookup (i : Nat) (s : Text) :
    Exec (concrete (.text s)) (.bin .coalesce (.leaf .input) (.leaf (.unit false i)))
      (Datum.text s).out := exec_iff.mpr rfl

theorem signed_zero : Exec (concrete (.number Number.negZero)) (.leaf (.test .isZero))
      (Datum.flag true).out ∧
    Exec (concrete (.number Number.negZero)) (.leaf (.test .isPosZero)) (Datum.flag false).out ∧
    Exec (concrete (.number Number.negZero)) fallback (Datum.number Number.negZero).out :=
  ⟨exec_iff.mpr rfl, exec_iff.mpr rfl, exec_iff.mpr rfl⟩

theorem nan_fallback : Exec (concrete (.number .nan)) fallback (Datum.number .nan).out ∧
    Exec (concrete (.number .nan)) byTruth (Datum.text [63]).out :=
  ⟨exec_iff.mpr rfl, exec_iff.mpr rfl⟩

end JsProof.Values.Examples

#print axioms JsProof.Values.Examples.from_source
#print axioms JsProof.Values.Examples.nullish
#print axioms JsProof.Values.Examples.falsy
#print axioms JsProof.Values.Examples.guarded
#print axioms JsProof.Values.Examples.surrogate
#print axioms JsProof.Values.Examples.optional
#print axioms JsProof.Values.Examples.inherited
#print axioms JsProof.Values.Examples.skip_lookup
#print axioms JsProof.Values.Examples.signed_zero
#print axioms JsProof.Values.Examples.nan_fallback

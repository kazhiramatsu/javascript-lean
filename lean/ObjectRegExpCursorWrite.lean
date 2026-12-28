import ObjectRegExpExec

/-! Conditional strict writes for RegExp.prototype[@@search]. The
canonical value domain identifies NaN with NaN and distinguishes signed
zeros. Object and symbol identity are retained, without coercion. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpQuery
open RegExpExec (Ops lastKey)
open Outcome (after Follows)
variable {S : Type} {ops : Ops S} {h t : Heap S} {i : ObjectId} {old next : Value}

def zero := Value.primitive (.number .posZero)

def strictWrite (ops : Ops S) (h : Heap S) (i : ObjectId) (v : Value) :=
  after (Objects.set ops.setter h i lastKey v (.object i) ops.fuel)
    fun ok t => some (if ok then (.normal (),t) else (.typeError,t))

def Written (ops : Ops S) (h : Heap S) (i : ObjectId) (v : Value) :=
  Follows (Objects.Set ops.setter h i lastKey v (.object i) ops.fuel)
    (fun ok t out => (if ok then (.normal (),t) else (.typeError,t)) = out)

theorem strict_iff : strictWrite ops h i next = some out ↔ Written ops h i next out :=
  Outcome.after_iff (fun _ => set_iff.symm) (fun _ _ => ⟨Option.some.inj,congrArg some⟩)

theorem rejected (failed : Objects.Set ops.setter h i lastKey next (.object i) ops.fuel
    (.normal false,t)) : strictWrite ops h i next = some (.typeError,t) :=
  strict_iff.mpr (.normal failed rfl)

def adjust (ops : Ops S) (h : Heap S) (i : ObjectId) (old next : Value) :=
  if old = next then some (.normal (),h) else strictWrite ops h i next

inductive Adjusted (ops : Ops S) (h : Heap S) (i : ObjectId) (old next : Value) :
    Outcome S Unit → Prop where
  | unchanged : old = next → Adjusted ops h i old next (.normal (),h)
  | assigned : old ≠ next → Written ops h i next out → Adjusted ops h i old next out

theorem adjust_iff :
    adjust ops h i old next = some out ↔ Adjusted ops h i old next out := by
  constructor
  · intro ok
    unfold adjust at ok
    split at ok
    next eq => cases ok;exact .unchanged eq
    next ne => exact .assigned ne (strict_iff.mp ok)
  · intro ok
    cases ok with
    | unchanged eq => rw [adjust,ite_eq_left eq]
    | assigned ne write => rw [adjust,ite_eq_right ne];exact strict_iff.mpr write

theorem preserve (ops : Ops S) (h : Heap S) (i : ObjectId) (v : Value) :
    adjust ops h i v v = some (.normal (),h) := adjust_iff.mpr (.unchanged rfl)

theorem signed_zero (ops : Ops S) (h : Heap S) (i : ObjectId) :
    adjust ops h i (.primitive (.number .negZero)) zero = strictWrite ops h i zero ∧
    adjust ops h i zero (.primitive (.number .negZero)) =
      strictWrite ops h i (.primitive (.number .negZero)) := ⟨rfl,rfl⟩

theorem number_adjusted (ops : Ops S) (h : Heap S) (i : ObjectId) (x y : Values.Number) :
    adjust ops h i (.primitive (.number x)) (.primitive (.number y)) =
      if x.sameValue y then some (.normal (),h)
      else strictWrite ops h i (.primitive (.number y)) := by
  by_cases eq : x = y
  · subst y
    rw [preserve,ite_eq_left ((Values.Number.sameValue_iff x x).mpr rfl)]
  · have ne : Value.primitive (.number x) ≠ .primitive (.number y) :=
      fun h => eq (Values.Datum.number.inj (Value.primitive.inj h))
    rw [adjust,ite_eq_right ne,ite_eq_right (fun same => eq ((Values.Number.sameValue_iff x y).mp same))]

end JsProof.Objects.RegExpQuery

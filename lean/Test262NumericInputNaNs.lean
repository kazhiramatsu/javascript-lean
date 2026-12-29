import Test262NumericInputArray
import Test262KeyedValidNaN
import ObjectDenseForEach

/-!
The nans.js profile uses the existing evaluation of all nine helper expressions. Every callback includes the actual index, receiver and value through the full dense ArrayCallback model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericInput
open JsProof.Values JsProof.Objects
open JsProof.Test262.NumericGlobals (Predicate Invoked V)
open JsProof.Objects.Conversion (valueOfKey toStringKey)

open KeyedValid.NanInputs (inputs inputs_nan)

def empty : Store := ⟨[],()⟩
def nonNumeric : Datum := .number .nan
def roster := List.replicate 9 nonNumeric

theorem roster_eval : ∃ ns, inputs = some ns ∧ ns.map Datum.number = roster :=
  ⟨_,inputs_nan,rfl⟩

/-- The pinned callback's label appends a one-digit number to a constant
string. The ToString operation cannot call user code in this branch. -/
def callback : DenseForEach.Body Nat := fun i v position => do
  guard (position = i ∧ i < 9)
  let (.normal true,_) ← NumericGlobals.run ops .nan empty [.primitive v] | none
  guard (NumberText.render (.ofNat i) = some [48+i])
  return position + 1

theorem callback_enter (hit : callback i x start = some finish) :
    i = start ∧ i < 9 ∧ finish = start + 1 ∧
    Invoked ops .nan empty [.primitive x] (.normal true,empty) ∧
    NumberText.render (.ofNat i) = some [48+i] := by
  unfold callback at hit
  have check := fun {a : Prop} [Decidable a] {f : Unit → Option Nat} =>
      show (guard a >>= f) = some finish → a ∧ f () = some finish from by
        by_cases yes : a
        · rw [guard,ite_eq_left yes]; exact fun done => ⟨yes,done⟩
        · rw [guard,ite_eq_right yes]; intro done; cases done
  obtain ⟨⟨eq,size⟩,rest⟩ := check hit
  obtain ⟨⟨r,t⟩,called,tail⟩ := Assign.bind_some_iff.mp rest
  cases r with
  | normal b =>
    cases b with
    | false => cases tail
    | true =>
      obtain ⟨digits,done⟩ := check tail
      cases done
      have clean : t = empty := by
        obtain ⟨_,step,_⟩ := NumericGlobals.boolean.mp called
        cases step with
        | value value _ => cases value; rfl
      subst t
      exact ⟨eq.symm,size,rfl,NumericGlobals.invoked_iff.mp called,digits⟩
  | _ => cases tail

def Traversal := DenseForEach.Traversed callback 0 roster 0 9

theorem traversal : Traversal := by
  change DenseForEach.Traversed callback 0
    [nonNumeric,nonNumeric,nonNumeric,nonNumeric,nonNumeric,nonNumeric,nonNumeric,nonNumeric,nonNumeric] 0 9
  exact .cons (t := 1) (by kernel_rfl) (.cons (t := 2) (by kernel_rfl)
    (.cons (t := 3) (by kernel_rfl) (.cons (t := 4) (by kernel_rfl)
    (.cons (t := 5) (by kernel_rfl) (.cons (t := 6) (by kernel_rfl)
    (.cons (t := 7) (by kernel_rfl) (.cons (t := 8) (by kernel_rfl)
    (.cons (t := 9) (by kernel_rfl) .nil))))))))

def Loop := ArrayCallback.Executes (DenseForEach.ops callback)
  (DenseForEach.heap 0 roster 0 true) DenseForEach.request
    ⟨.normal .undef,DenseForEach.heap 9 [] 9,DenseForEach.events 0 roster⟩

theorem executed : Loop :=
  DenseForEach.Traversed.executed traversal (by decide)

end JsProof.Test262.NumericInput

import Test262IntlSegmentOffsetCoercion

/-!
The extra default-hint conversion is made only in the second program and only after containing's number conversion. The shared heap is preserved across all uses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentOffset
open Values Objects


open GeneratorMeta (V)
open IntlSegmentIndex (initial objectOK admitted)
open IntlSegments (storage current createdHere)
open Intl.Segments (Boundary containing inside)
open ArraySearch (truncate)

def wanted (one : Bool) := if one then 1 else 0

def message (x : V) : Option Text := do
  let (.normal y,_) ← Conversion.Exotic.run (methods true) sym initial none x | none
  let .normal s ← codec.asText y | none
  return s

def check (one : Bool) (x : V) :=
  objectOK x && (match convert one initial x with
  | some (.normal y,_) => decide (truncate y = .natural (wanted one))
  | _ => false) && (!one || (message x).isSome)

def Message (x : V) :=
  ∃ y s, Conversion.Exotic.Converts (methods true) sym initial none x (.normal y,initial) ∧
    codec.asText y = some (.normal s) ∧ Text.Representable s

theorem written {x} (allow : objectOK x = true) (ok : (message x).isSome = true) :
    Message x := by
  rw [message] at ok
  cases run : Conversion.Exotic.run (methods true) sym initial none x with
  | none => rw [run] at ok; cases ok
  | some pair =>
    obtain ⟨c,t⟩ := pair
    have eq := same (admitted allow) (.inl rfl) run
    subst t
    rw [run] at ok
    cases c with
    | typeError | throwValue => cases ok
    | normal y =>
      change (do
        let .normal text ← codec.asText y | none
        return text).isSome = true at ok
      cases h : codec.asText y with
      | none => rw [h] at ok; cases ok
      | some d =>
        rw [h] at ok
        cases d with
        | typeError | throwValue => cases ok
        | normal s => exact ⟨_,_,Conversion.Exotic.run_iff.mp run,h,Strings.rendered h⟩

def Converted (one : Bool) (x : V) :=
  ∃ n, Strings.Coerced (ops one) initial x .number codec.asNumber (.normal n,initial) ∧
    truncate n = .natural (wanted one) ∧
    (∀ s : Text, wanted one < s.length → ∀ find : Boundary Unit,
      containing (storage s) current x initial (convert one) find =
        find (IntlSegments.input s) (wanted one) initial) ∧
    (one = true → Message x)

theorem converted {one x} (ok : check one x = true) : Converted one x := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨allow,number⟩,msg⟩ := ok
  cases read : convert one initial x with
  | none => rw [read] at number;cases number
  | some pair =>
    obtain ⟨c,t⟩ := pair
    have eq := preserves (admitted allow) read
    subst t
    rw [read] at number
    cases c with
    | typeError | throwValue => cases number
    | normal n =>
      have tr : truncate n = .natural (wanted one) := of_decide_eq_true number
      refine ⟨n,Strings.coerce_iff.mp read,tr,?_,?_⟩
      · exact fun s h => inside (createdHere s).data read tr h
      · intro yes
        subst one
        exact written allow msg

def table (one) :=
  match evaluate (samples one) with
  | none => false
  | some vs => vs.all (check one)

structure Rows (one : Bool) (vs : List V) : Prop where
  initialized : Evaluated (samples one) vs
  amount : vs.length = if one then 11 else 27
  visit : IntlSegmentIndex.Visit.Holds vs (check one)
  used : ∀ x ∈ vs, Converted one x

theorem rows {one} (ok : table one = true) : ∃ vs, Rows one vs := by
  rw [table] at ok
  cases built : evaluate (samples one) with
  | none => rw [built] at ok; cases ok
  | some xs =>
    rw [built] at ok
    have proof := evaluated built
    have n := count proof
    refine ⟨xs,proof,?_,IntlSegmentIndex.Visit.traversal ?_ ok,?_⟩
    · rw [n];cases one <;> rfl
    · rw [n];cases one <;> decide
    · exact fun _ h => converted ((checked_all ..).mp ok _ h)

end JsProof.Test262.IntlSegmentOffset

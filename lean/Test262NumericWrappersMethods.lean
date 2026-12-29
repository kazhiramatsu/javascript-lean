import Test262NumericWrappersRealm

/-!
Use ordinary Get at the projected prototype chain and brand-checked
Boolean, String and Number methods. ToString and ToNumber use different
hints. In the supported numeric spelling domain, signed zero is erased
by ToString before parsing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericWrappers
open JsProof.Values JsProof.Objects
open NumericPrefix (V Op Policy Expected)
open BoxedBrand (Family World)

def never : Calls BoxedBrand.State := fun _ _ _ h => (.typeError,h)
def read (h : World) (i : ObjectId) (k : Key) := get never h i k (.object i) 3

def numberString (h : World) (this : V) : Option (Objects.Completion V) := do
  let some (.number n) := BoxedBrand.unbox .number h.extra.slots this | return .typeError
  return .normal (.primitive (.text (← NumberText.render n)))

inductive Method where
  | numberString
  | base (m : BoxedBrand.Method)

def entry : V → Option Method
  | .object 8 => some (.base .booleanText)
  | .object 9 => some (.base .booleanValue)
  | .object 10 => some .numberString
  | .object 11 => some (.base .numberValue)
  | .object 12 => some (.base .stringText)
  | .object 13 => some (.base .stringValue)
  | _ => none

def call (h : World) (f this : V) (args : List V) : Option (Outcome BoxedBrand.State V) := do
  let [] := args | none
  let m ← entry f
  match m with
  | .base k => return (BoxedBrand.invoke k h.extra.slots this [],h)
  | .numberString => return (← numberString h this,h)

def methods : Conversion.Operations BoxedBrand.State :=
  ⟨read,fun _ f => (entry f).isSome,call⟩
def codec : Strings.Codec := ⟨NumberText.render,fun _ => none,NumericText.toNumber⟩
def ops : Strings.Ops BoxedBrand.State :=
  ⟨codec,methods,0,fun _ _ => none⟩

theorem number_string (h : World) :
    numberString h v = some (.normal (.primitive (.text s))) ↔
    ∃ n, BoxedBrand.ThisValue .number h.extra.slots v (.number n) ∧ NumberText.render n = some s := by
  constructor
  · intro ok
    unfold numberString at ok
    split at ok
    next n eq =>
      obtain ⟨s',hit,done⟩ := Assign.bind_some_iff.mp ok
      cases done
      exact ⟨n,BoxedBrand.unbox_iff.mp eq,hit⟩
    next => cases ok
  · rintro ⟨n,valid,yes⟩
    rw [numberString,BoxedBrand.unbox_iff.mpr valid]
    dsimp only
    rw [yes]
    rfl

theorem number_inherits : BoxedBrand.Reads BoxedBrand.initial 3 "toString" 10 := by
  intro call
  exact ⟨_,.own (BoxedBrand.home .number) rfl,.data⟩

theorem holds (h : World) (m : BoxedBrand.Method) (v : V) :
    call h (.object m.id) v [] = some (BoxedBrand.invoke m h.extra.slots v [],h) := by
  cases m <;> rfl

theorem number_return (ok : call h (.object 10) v [] = some (.normal (.primitive (.text s)),u)) :
    ∃ n, BoxedBrand.ThisValue .number h.extra.slots v (.number n) ∧
      NumericText.toNumber s = some (NumberText.canonical n) := by
  have eq : numberString h v = some (.normal (.primitive (.text s))) := by
    change (numberString h v).bind (fun r => some (r,h)) = _ at ok
    obtain ⟨_,read,result⟩ := Assign.bind_some_iff.mp ok
    cases result
    exact read
  obtain ⟨n,valid,r⟩ := (number_string h).mp eq
  exact ⟨n,valid,NumberText.roundtrip r⟩

-- The maximal prefix is the entire rendering. This implication makes
-- the parseFloat answer independent of a choice of equivalent spelling.
theorem spelling (n : Number) {s : Text} (bound : s.length ≤ 1024)
    (start : s.dropWhile NumericText.space = s)
    (endOk : NumericText.decimal s = some l)
    (round : NumericText.evaluate (some l) = some (NumberText.canonical n)) :
    NumericPrefix.parseFloat s = some (NumberText.canonical n) := by
  have best : NumericPrefix.Longest s s.length (some l) := by
    refine ⟨s.length,Nat.le_refl _,?_,fun _ gt le => False.elim (Nat.not_lt_of_ge le gt)⟩
    rw [List.take_length,endOk]
  rw [NumericPrefix.parseFloat]
  dsimp only
  rw [start,ite_eq_left bound,NumericPrefix.longest_iff.mpr best,round]

end JsProof.Test262.NumericWrappers

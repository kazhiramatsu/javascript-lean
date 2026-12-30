import Test262IntlSegmentOffsetValues

/-!
The closure on the third object ignores its argument, but the call still
receives exactly the number hint during containing and the default hint
during diagnostic concatenation. Ordinary objects try inherited valueOf
before the own toString. Reuse the existing realm with the three methods.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentOffset
open Values Objects


open IntlSegmentIndex (initial exoticKey Admitted)
open IntlConstruction (calls)
open GeneratorMeta (V num str ascii)
open Conversion (Operations valueOfKey toStringKey)

def tenth := (NumericText.toNumber (ascii "0.1")).getD .nan

theorem tenth_read : NumericText.toNumber (ascii "0.1") = some tenth := by kernel_rfl

def stringResult (one : Bool) := str (if one then "1" else "-0.1")
def numberResult (one : Bool) : V := if one then num 1 else .primitive (.number tenth)
def customResult (one : Bool) : V := if one then num 1 else .primitive (.number tenth.negate)

def methods (one : Bool) : Operations Unit :=
  { IntlSegmentIndex.methods 0 with
    call := fun h fn self args =>
      match fn,self,args with
      | .object 17,.object 18,[] => some (.normal self,h)
      | .object 21,.object 18,[] => some (.normal (stringResult one),h)
      | .object 22,.object 19,[] => some (.normal (numberResult one),h)
      | .object 23,.object 20,[_] => some (.normal (customResult one),h)
      | _,_,_ => none }

def codec : Strings.Codec := ⟨NumberText.render,fun _ => none,NumericText.toNumber⟩
def sym := Symbols.Constant.toPrimitive.id
def ops (one : Bool) : Strings.Ops Unit :=
  ⟨codec,methods one,sym,fun _ _ => none⟩
def convert (one : Bool) := Strings.toNumber (ops one)

structure Ordered (one : Bool) : Prop where
  literal : NumericText.toNumber (ascii "0.1") = some tenth
  inherited : Get calls initial 18 valueOfKey (.object 18) 2 (.normal (.object 17),initial)
  skipped : Conversion.attempt (methods one) initial 18 valueOfKey = some (.normal none,initial)
  accepted : Conversion.attempt (methods one) initial 18 toStringKey =
    some (.normal (some (stringResult one)),initial)
  chosen : Get calls initial 20 exoticKey (.object 20) 2 (.normal (.object 23),initial)
  string : ∀ hint, hint = none ∨ hint = some .number →
    Conversion.Exotic.Converts (methods one) sym initial hint (.object 18)
      (.normal (stringResult one),initial)
  number : ∀ hint, hint = none ∨ hint = some .number →
    Conversion.Exotic.Converts (methods one) sym initial hint (.object 19)
      (.normal (numberResult one),initial)
  custom : ∀ hint, Conversion.Exotic.Converts (methods one) sym initial hint (.object 20)
      (.normal (customResult one),initial)
  arg : Conversion.Exotic.argument (some .number) = str "number" ∧
    Conversion.Exotic.argument none = str "default"

theorem ordered (one) : Ordered one := by
  refine ⟨tenth_read,get_iff.mpr rfl,rfl,rfl,get_iff.mpr rfl,?_,?_,?_,rfl,rfl⟩
  · rintro h (rfl|rfl) <;> exact Conversion.Exotic.run_iff.mp rfl
  · rintro h (rfl|rfl) <;> cases one <;> exact Conversion.Exotic.run_iff.mp rfl
  · intro h; cases one <;> exact Conversion.Exotic.run_iff.mp rfl

theorem same {one x c t} (allow : Admitted x) {hint}
    (ok : hint = none ∨ hint = some .number)
    (hit : Conversion.Exotic.run (methods one) sym initial hint x = some (c,t)) : t = initial := by
  cases x with
  | primitive | symbol => cases hit; rfl
  | object i =>
    rw [Admitted] at allow
    rcases allow with rfl | rfl | rfl
    · rw [Conversion.Exotic.run_iff.mpr ((ordered one).string _ ok)] at hit; cases hit; rfl
    · rw [Conversion.Exotic.run_iff.mpr ((ordered one).number _ ok)] at hit; cases hit; rfl
    · rw [Conversion.Exotic.run_iff.mpr ((ordered one).custom _)] at hit; cases hit; rfl

theorem preserves {one x c t} (allow : Admitted x)
    (run : convert one initial x = some (c,t)) : t = initial := by
  rw [convert,Strings.toNumber,Strings.coerce] at run
  obtain ⟨⟨v,u⟩,first,rest⟩ := Assign.bind_some_iff.mp run
  have unchanged := same (one:=one) allow (.inr rfl) first
  subst u
  cases v with
  | typeError | throwValue => cases rest; rfl
  | normal val =>
    change (codec.asNumber val).map (fun e => (e,initial)) = some (c,t) at rest
    cases h : codec.asNumber val <;> rw [h] at rest <;> cases rest
    rfl

end JsProof.Test262.IntlSegmentOffset

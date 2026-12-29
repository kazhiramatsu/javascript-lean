import Test262NumberHooksRealm

/-!
The order does not depend on literal insertion order or an unrelated method named ToNumber. Only an object result calls the second method. The trace retains allocations even when neither result is primitive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberHooks
open JsProof.Values JsProof.Objects

def order (s : Site) (m : Methods) : Log :=
  let val : Event := ⟨s,if m.value.isSome then .value else .baseValue⟩
  let str : Event := ⟨s,if m.text.isSome then .string else .baseString⟩
  match m.value with
  | none | some .fresh => [val,str]
  | some _ => [val]

def count : Option Body → Nat
  | some .fresh | some .raise => 1
  | _ => 0

def allocated (m : Methods) : Nat :=
  match m.value with
  | none => count m.text
  | some .fresh => 1 + count m.text
  | some _ => count m.value

def trace (m : Methods) :=
  (Conversion.Exotic.run (conversion .left m) Symbols.Constant.toPrimitive.id (initial m {})
    (some .number) (.object Site.left.id)).map fun o => (o.2.extra,o.2.nodes.length)

def Traced (m : Methods) :=
  trace m = some (order .left m,(initial m {}).nodes.length + allocated m)

theorem inherited_trace (t : Option Body) (i : Option Nat) (b : Bool) :
    Traced ⟨none,t,i,b⟩ := by
  cases t with
  | none => cases b <;> cases i <;> rfl
  | some fn => cases fn <;> cases b <;> cases i <;> rfl

theorem fresh_trace (t : Option Body) (i : Option Nat) (b : Bool) :
    Traced ⟨some .fresh,t,i,b⟩ := by
  cases t with
  | none => cases b <;> cases i <;> rfl
  | some fn => cases fn <;> cases b <;> cases i <;> rfl

theorem exact_trace (m : Methods) : Traced m := by
  obtain ⟨v,t,i,b⟩ := m
  cases v with
  | none => exact inherited_trace t i b
  | some fn =>
    cases fn with
    | fresh => exact fresh_trace t i b
    | text | raise => cases t <;> cases b <;> cases i <;> rfl

theorem Coerced.effects {out : Result} (ok : Coerced .left m (initial m {}) out) :
    out.2.extra = order .left m ∧ out.2.nodes.length = (initial m {}).nodes.length + allocated m := by
  have found := exact_trace m
  unfold Traced trace at found
  cases ok with
  | typeError run | thrown run | value run _ =>
    rw [show Conversion.Exotic.run (conversion .left m) Symbols.Constant.toPrimitive.id (initial m {})
        (some .number) (.object Site.left.id) = some _ from Conversion.Exotic.run_iff.mpr run] at found
    exact Prod.mk.inj (Option.some.inj found)

theorem first_throw (t : Option Body) (i : Option Nat) (b : Bool) :
    let m : Methods := ⟨some .raise,t,i,b⟩
    let h := initial m {}
    attempt .left m h = some (.throwValue (.object 16),((record .left .value h).allocate harnessError).2) := by
  cases t <;> cases b <;> cases i <;> rfl

end JsProof.Test262.NumberHooks

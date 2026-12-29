import Test262ShadowBase
import ObjectStringConversion

/-!
ShadowRealm draft §§3.4.1 and 3.4.2. The call is entered after
ordinary argument evaluation. Invalid new expressions fail before the
method body, invalid receivers before conversion. Only the import
specifier is coerced. The export name is tested afterwards.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowGate
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (Site V num str fresh initial realm construct validate)

inductive Method where
  | evaluate | importValue
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.site : Method → Site
  | .evaluate => .evaluate
  | .importValue => .importValue

def Method.name : Method → String
  | .evaluate => "evaluate"
  | .importValue => "importValue"

inductive Request where
  | eval (code : Text)
  | load (specifier name : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def asText : V → Option Text
  | .primitive (.text s) => some s
  | _ => none

variable {S : Type}

/-- A successful request is ready for the next phase. A throw here
cannot start an import, schedule a job or parse a script. -/
def check (brand : Heap S → V → Bool) (ops : Strings.Ops S)
    (h : Heap S) (method : Method) (constructing : Bool) (receiver input other : V) :
    Option (Outcome S Request) :=
  if constructing || !brand h receiver then some (.typeError,h)
  else match method with
  | .evaluate =>
    match asText input with
    | some s => some (.normal (.eval s),h)
    | none => some (.typeError,h)
  | .importValue => do
    let spec ← Strings.toText ops h input
    spec.bind fun s t =>
      match asText other with
      | some k => some (.normal (.load s k),t)
      | none => some (.typeError,t)



def Translated (ops : Strings.Ops S) (h : Heap S) (x : V) :=
  Strings.Coerced ops h x .string ops.codec.asText

inductive Checked (brand : Heap S → V → Bool) (ops : Strings.Ops S) (h : Heap S)
    (r x y : V) : Method → Bool → Outcome S Request → Prop where
  | newTarget : Checked brand ops h r x y m true (.typeError,h)
  | invalid : brand h r = false → Checked brand ops h r x y m false (.typeError,h)
  | source : brand h r = true → asText x = none →
      Checked brand ops h r x y .evaluate false (.typeError,h)
  | code : brand h r = true → asText x = some s →
      Checked brand ops h r x y .evaluate false (.normal (.eval s),h)
  | conversion : brand h r = true → Translated ops h x (.typeError,t) →
      Checked brand ops h r x y .importValue false (.typeError,t)
  | abrupt : brand h r = true → Translated ops h x (.throwValue e,t) →
      Checked brand ops h r x y .importValue false (.throwValue e,t)
  | key : brand h r = true → Translated ops h x (.normal s,t) → asText y = none →
      Checked brand ops h r x y .importValue false (.typeError,t)
  | request : brand h r = true → Translated ops h x (.normal s,t) → asText y = some k →
      Checked brand ops h r x y .importValue false (.normal (.load s k),t)

variable {brand : Heap S → V → Bool} {ops : Strings.Ops S}
  {h t : Heap S} {r x y : V} {m : Method} {ctor : Bool}

theorem Checked.execution (e : Checked brand ops h r x y m ctor out) :
    check brand ops h m ctor r x y = some out := by
  cases e with
  | newTarget => rfl
  | invalid bad => unfold check;rw [bad];rfl
  | source yes k | code yes k => rw [check,yes,k];rfl
  | conversion yes done | abrupt yes done =>
    rw [check,yes]
    dsimp only [Strings.toText]
    rw [Strings.coerce_iff.mpr done]
    rfl
  | key yes done k | request yes done k =>
    rw [check,yes]
    dsimp only [Strings.toText]
    rw [Strings.coerce_iff.mpr done]
    dsimp only [Bind.bind,Option.bind,Outcome.bind]
    rw [k];rfl

theorem check_iff : check brand ops h m ctor r x y = some out ↔
    Checked brand ops h r x y m ctor out := by
  refine ⟨?_,Checked.execution⟩
  intro ok
  cases ctor with
  | true => cases ok;exact .newTarget
  | false =>
    unfold check at ok
    cases a : brand h r with
    | false => rw [a] at ok;cases ok;exact .invalid a
    | true =>
      rw [a] at ok
      cases m with
      | evaluate =>
        dsimp only at ok
        cases source : asText x with
        | none => rw [source] at ok;cases ok;exact .source a source
        | some s => rw [source] at ok;cases ok;exact .code a source
      | importValue =>
        dsimp only at ok
        obtain ⟨⟨c,u⟩,hit,tail⟩ := Assign.bind_some_iff.mp ok
        have translated : Translated ops h x (c,u) := Strings.coerce_iff.mp hit
        cases c with
        | typeError => cases tail;exact .conversion a translated
        | throwValue => cases tail;exact .abrupt a translated
        | normal s =>
          dsimp only [Outcome.bind] at tail
          cases test : asText y with
          | none => rw [test] at tail;cases tail;exact .key a translated test
          | some k => rw [test] at tail;cases tail;exact .request a translated test

theorem rejected_new (method : Method) (ops : Strings.Ops S) (brand : Heap S → V → Bool)
    (h : Heap S) (r x y : V) :
    method.site.constructible = false ∧
    check brand ops h method true r x y = some (.typeError,h) := by
  cases method <;> exact ⟨rfl,rfl⟩

theorem unchanged_invalid (bad : brand h r = false) (ops : Strings.Ops S)
    (method : Method) (x y : V) :
    check brand ops h method false r x y = some (.typeError,h) :=
  Checked.execution (.invalid bad)

theorem untouched_name (yes : brand h r = true) (converted : Translated ops h x (.normal s,t))
    (bad : asText y = none) :
    check brand ops h .importValue false r x y = some (.typeError,t) :=
  Checked.execution (.key yes converted bad)

theorem abrupt_first (yes : brand h r = true) (error : Translated ops h x (.throwValue e,t))
    (y : V) : check brand ops h .importValue false r x y = some (.throwValue e,t) :=
  Checked.execution (.abrupt yes error)

end JsProof.Test262.ShadowGate

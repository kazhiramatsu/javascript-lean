import ObjectToPrimitiveLaws

/-! ECMA-262 (2025) §§7.1.1 and 7.3.10. GetMethod on the realm's
well-known Symbol.toPrimitive precedes OrdinaryToPrimitive. The
receiver's identity, the one hint argument and the heap after each
lookup and call are explicit. An absent or null method permits the
ordinary fallback. An object returned by the exotic hook throws. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Conversion.Exotic

def argument : Option Hint → Value
  | none => .primitive (.text [100,101,102,97,117,108,116])
  | some .number => .primitive (.text [110,117,109,98,101,114])
  | some .string => .primitive (.text [115,116,114,105,110,103])

def absent : Value → Bool
  | .primitive .undef | .primitive .null => true
  | _ => false

variable {S : Type}

def conclude (out : Outcome S Value) : Outcome S Value :=
  finish (out.map candidate)

def fromObject (ops : Operations S) (sym : SymbolId) (h : Heap S) (i : ObjectId)
    (hint : Option Hint) : Option (Outcome S Value) :=
  (ops.get h i (.symbol sym)).bind fun out =>
    Outcome.bind out fun method t =>
      if absent method then ordinary ops t i (hint.getD .number)
      else if ops.callable t method then
        (ops.call t method (.object i) [argument hint]).map conclude
      else some (.typeError,t)

def run (ops : Operations S) (sym : SymbolId) (h : Heap S) (hint : Option Hint) :
    Value → Option (Outcome S Value)
  | .object i => fromObject ops sym h i hint
  | v => some (.normal v,h)

inductive FromObject (ops : Operations S) (sym : SymbolId) (h : Heap S)
    (i : ObjectId) (hint : Option Hint) : Outcome S Value → Prop where
  | typeError : ops.get h i (.symbol sym) = some (.typeError,t) →
      FromObject ops sym h i hint (.typeError,t)
  | thrown : ops.get h i (.symbol sym) = some (.throwValue e,t) →
      FromObject ops sym h i hint (.throwValue e,t)
  | fallback : ops.get h i (.symbol sym) = some (.normal method,t) →
      absent method = true → Ordinary ops t i (hint.getD .number) out →
      FromObject ops sym h i hint out
  | invalid : ops.get h i (.symbol sym) = some (.normal method,t) →
      absent method = false → ops.callable t method = false →
      FromObject ops sym h i hint (.typeError,t)
  | called : ops.get h i (.symbol sym) = some (.normal method,t) →
      absent method = false → ops.callable t method = true →
      ops.call t method (.object i) [argument hint] = some out →
      FromObject ops sym h i hint (conclude out)

def Converts (ops : Operations S) (sym : SymbolId) (h : Heap S) (hint : Option Hint) :
    Value → Outcome S Value → Prop
  | .object i,out => FromObject ops sym h i hint out
  | v,out => out = (.normal v,h)

variable {ops : Operations S} {sym : SymbolId} {h t u : Heap S} {i j : ObjectId}
  {hint : Option Hint} {v m x e : Value} {out other : Outcome S Value}

theorem FromObject.exec (steps : FromObject ops sym h i hint out) :
    fromObject ops sym h i hint = some out := by
  cases steps with
  | typeError get | thrown get => rw [fromObject,get];rfl
  | fallback get yes step =>
    rw [fromObject,get]
    dsimp only [Option.bind,Outcome.bind]
    rw [ite_eq_left yes]
    exact step.run
  | invalid get no bad =>
    rw [fromObject,get]
    dsimp only [Option.bind,Outcome.bind]
    rw [no,bad];rfl
  | called get no ok call =>
    rw [fromObject,get]
    dsimp only [Option.bind,Outcome.bind]
    rw [no,ok,call];rfl

theorem fromObject_iff :
    fromObject ops sym h i hint = some out ↔ FromObject ops sym h i hint out := by
  refine ⟨?_,FromObject.exec⟩
  intro ok
  obtain ⟨⟨c,next⟩,get,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | typeError => cases rest;exact .typeError get
  | throwValue => cases rest;exact .thrown get
  | normal method =>
    dsimp only [Outcome.bind] at rest
    split at rest
    next yes => exact .fallback get yes (ordinary_iff.mp rest)
    next no =>
      split at rest
      next called =>
        obtain ⟨_,call,rfl⟩ := Assign.map_some rest
        exact .called get (Bool.eq_false_iff.mpr no) called call
      next invalid =>
        cases rest
        exact .invalid get (Bool.eq_false_iff.mpr no) (Bool.eq_false_iff.mpr invalid)

theorem run_iff : run ops sym h hint v = some out ↔ Converts ops sym h hint v out := by
  cases v with
  | object => exact fromObject_iff
  | _ => exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩

theorem Converts.unique (left : Converts ops sym h hint v out)
    (right : Converts ops sym h hint v other) : out = other :=
  Option.some.inj ((run_iff.mpr left).symm.trans (run_iff.mpr right))

theorem conclude_value (ok : conclude out = (.normal v,t)) :
    out = (.normal v,t) ∧ IsPrimitive v := by
  obtain ⟨result,after⟩ := out
  cases result with
  | normal val =>
    cases val with
    | object => cases ok
    | _ => cases ok;exact ⟨rfl,True.intro⟩
  | _ => cases ok

theorem FromObject.primitive (step : FromObject ops sym h i hint (.normal v,t)) :
    IsPrimitive v := by
  generalize eq : (Completion.normal v,t) = out at step
  cases step with
  | fallback _ _ value => subst out;exact value.primitive
  | called => exact (conclude_value eq.symm).2
  | _ => cases eq

theorem Converts.primitive (step : Converts ops sym h hint x (.normal v,t)) : IsPrimitive v := by
  cases x with
  | object => exact FromObject.primitive step
  | primitive d =>
    change (Completion.normal v,t) = (.normal (Value.primitive d),h) at step
    cases step;exact True.intro
  | symbol id =>
    change (Completion.normal v,t) = (.normal (Value.symbol id),h) at step
    cases step;exact True.intro

theorem object_error (get : ops.get h i (.symbol sym) = some (.normal m,t))
    (someMethod : absent m = false) (yes : ops.callable t m = true)
    (call : ops.call t m (.object i) [argument hint] = some (.normal (.object j),u)) :
    Converts ops sym h hint (.object i) (.typeError,u) :=
  FromObject.called get someMethod yes call

theorem call_throws (get : ops.get h i (.symbol sym) = some (.normal m,t))
    (someMethod : absent m = false) (yes : ops.callable t m = true)
    (call : ops.call t m (.object i) [argument hint] = some (.throwValue e,u)) :
    Converts ops sym h hint (.object i) (.throwValue e,u) :=
  FromObject.called get someMethod yes call

end JsProof.Objects.Conversion.Exotic

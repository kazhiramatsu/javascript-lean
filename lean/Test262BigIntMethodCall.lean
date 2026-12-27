import Test262BigIntMethodValue

/-! Undefined as the original radix defaults to ten. Undefined
returned by coercion is instead a Number conversion to NaN. The
successful radix interval is a subset of ToIndex's interval. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntMethod
open Objects
open Values (Datum)
open BigIntWidth (Input Fault Output)

def restrict : Output Nat → Output Nat
  | .error e => .error e
  | .ok r => if 2 ≤ r ∧ r ≤ 36 then .ok r else .error .rangeError

theorem restricted (ok : restrict input = .ok r) : input = .ok r ∧ BigIntRadix.Valid r := by
  cases input with
  | error => cases ok
  | ok =>
    rw [restrict] at ok
    split at ok
    next valid => cases ok;exact ⟨rfl,valid⟩
    next => cases ok

theorem allowed_number : restrict (BigIntWidth.indexNumber n) = .ok r ↔
    ArraySearch.truncate n = .natural r ∧ BigIntRadix.Valid r := by
  constructor
  · intro ok
    obtain ⟨eq,valid⟩ := restricted ok
    exact ⟨(BigIntWidth.index_iff.mp eq).1,valid⟩
  · rintro ⟨trunc,valid⟩
    have ok := BigIntWidth.index_iff.mpr ⟨trunc,Nat.le_trans valid.2 (by decide)⟩
    rw [ok,restrict]
    exact ite_eq_left valid

def omitted : Input → Bool
  | .direct (.primitive .undef) => true
  | _ => false

def radix (arg : Input) : Option (Output Nat) := do
  if omitted arg then return .ok 10
  let result ← BigIntWidth.prepare 0 arg
  return restrict (← BigIntWidth.asIndex result.result)

inductive Coerced (arg : Input) : Output Nat → Prop where
  | defaultBase : omitted arg = true → Coerced arg (.ok 10)
  | explicit {r : BigIntWidth.Raw} : omitted arg = false → BigIntWidth.Prepared 0 arg r →
      BigIntWidth.asIndex r.result = some b → Coerced arg (restrict b)

theorem radix_iff : radix arg = some r ↔ Coerced arg r := by
  constructor
  · intro ok
    cases h : omitted arg with
    | true => rw [radix,ite_eq_left h] at ok;cases ok;exact .defaultBase h
    | false =>
      rw [radix,ite_eq_right (by rw [h];decide)] at ok
      obtain ⟨_,ready,last⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,index,last⟩ := Assign.bind_some_iff.mp last
      cases last;exact .explicit h (BigIntWidth.prepare_iff.mp ready) index
  · intro spec
    cases spec with
    | defaultBase h => rw [radix,ite_eq_left h];rfl
    | explicit h ready index =>
      rw [radix,ite_eq_right (by rw [h];decide),BigIntWidth.prepare_iff.mpr ready]
      dsimp only [Bind.bind,Option.bind]
      rw [index];rfl

theorem Coerced.valid (ok : Coerced arg (.ok r)) : BigIntRadix.Valid r := by
  have out := radix_iff.mpr ok
  rw [radix] at out
  split at out
  next => cases out;exact ⟨by decide,by decide⟩
  next =>
    obtain ⟨_,_,last⟩ := Assign.bind_some_iff.mp out
    obtain ⟨b,_,last⟩ := Assign.bind_some_iff.mp last
    exact (restricted (Option.some.inj last)).2

inductive Result where
  | value (d : Datum)
  | error (e : Fault)
  deriving Repr, Lean.ToExpr, DecidableEq

def invoke (x : Receiver) (m : Method) (arg : Input) : Option Result := do
  match ← brand x with
  | none => return .error .typeError
  | some z =>
    match m with
    | .valueOf => return .value (.big z)
    | .toString =>
      match ← radix arg with
      | .error e => return .error e
      | .ok r => return .value (.text (BigIntRadix.render r z))

inductive Called (x : Receiver) : Method → Input → Result → Prop where
  | invalid : brand x = some none → Called x method arg (.error .typeError)
  | value : Branded x z → Called x .valueOf arg (.value (.big z))
  | failed : Branded x z → Coerced arg (.error e) → Called x .toString arg (.error e)
  | display : Branded x z → Coerced arg (.ok r) → BigIntRadix.Spells r z units →
      Called x .toString arg (.value (.text units))

theorem invoke_iff : invoke x m arg = some result ↔ Called x m arg result := by
  constructor
  · intro ok
    obtain ⟨value,receiver,next⟩ := Assign.bind_some_iff.mp ok
    cases value with
    | none => cases next;exact .invalid receiver
    | some z =>
      have accepted := brand_iff.mp receiver
      cases m with
      | valueOf => cases next;exact .value accepted
      | toString =>
        obtain ⟨out,converted,last⟩ := Assign.bind_some_iff.mp next
        cases out with
        | error => cases last;exact .failed accepted (radix_iff.mp converted)
        | ok r =>
          cases last
          have got := radix_iff.mp converted
          exact .display accepted got ((BigIntRadix.render_iff got.valid).mp rfl)
  · intro done
    cases done with
    | invalid bad => rw [invoke,bad];rfl
    | value ok => rw [invoke,brand_iff.mpr ok];rfl
    | failed ok failure =>
      rw [invoke,brand_iff.mpr ok]
      dsimp only [Bind.bind,Option.bind]
      rw [radix_iff.mpr failure];rfl
    | display ok selected spelled =>
      rw [invoke,brand_iff.mpr ok]
      dsimp only [Bind.bind,Option.bind]
      rw [radix_iff.mpr selected,← (BigIntRadix.render_iff selected.valid).mpr spelled];rfl

theorem invalid_first (bad : brand x = some none) (arg : Input) :
    invoke x .toString arg = some (.error .typeError) := invoke_iff.mpr (.invalid bad)

theorem Called.deterministic (left : Called x m arg a) (right : Called x m arg b) : a = b :=
  Option.some.inj ((invoke_iff.mpr left).symm.trans (invoke_iff.mpr right))

end JsProof.Test262.BigIntMethod

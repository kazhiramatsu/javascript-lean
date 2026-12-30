import ObjectIntlDigitsAccess

/-!
A closed fragment of ordinary NumberFormat option literals. All digit
values reaching ToNumber are already primitive Numbers. The reader
never supplies accessors, boxed inputs, extra options or duplicate keys.
A named non-auto priority is a primitive string and cannot run user code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Digits.Access
open Values (Text Number)
open Options (ascii)

def numeric : Value → Option (Option Number)
  | .primitive .undef => some none
  | .primitive (.number n) => some (some n)
  | _ => none

def priority : Value → Option Priority
  | .primitive .undef => some .auto
  | .primitive (.text t) =>
    if t = ascii "morePrecision" then some .more
    else if t = ascii "lessPrecision" then some .less
    else if t = ascii "auto" then some .auto
    else none
  | _ => none

def read (o : Object) : Option Input := do
  let lo ← numeric (peek o "minimumFractionDigits")
  let hi ← numeric (peek o "maximumFractionDigits")
  let first ← numeric (peek o "minimumSignificantDigits")
  let last ← numeric (peek o "maximumSignificantDigits")
  let inc ← numeric (peek o "roundingIncrement")
  let kind ← priority (peek o "roundingPriority")
  return ⟨lo,hi,first,last,inc,kind⟩

def ToNumber (x : Value) (n : Option Number) :=
  (x = .undef ∧ n = none) ∨ ∃ value, x = .primitive (.number value) ∧ n = some value

theorem number {x n} (ok : numeric x = some n) : ToNumber x n := by
  cases x with
  | primitive d =>
    cases d with
    | undef => cases ok; exact .inl ⟨rfl,rfl⟩
    | number v => cases ok; exact .inr ⟨v,rfl,rfl⟩
    | _ => cases ok
  | _ => cases ok

structure Read (o : Object) (a : Input) : Prop where
  low : ToNumber (peek o "minimumFractionDigits") a.low
  high : ToNumber (peek o "maximumFractionDigits") a.high
  first : ToNumber (peek o "minimumSignificantDigits") a.first
  last : ToNumber (peek o "maximumSignificantDigits") a.last
  inc : ToNumber (peek o "roundingIncrement") a.increment
  kind : priority (peek o "roundingPriority") = some a.priority

theorem interpreted {o a} (ok : read o = some a) : Read o a := by
  obtain ⟨_,lo,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,hi,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,last,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,inc,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,kind,rest⟩ := Assign.bind_some_iff.mp rest
  cases rest
  exact ⟨number lo,number hi,number first,number last,number inc,kind⟩

end JsProof.Objects.Intl.Digits.Access

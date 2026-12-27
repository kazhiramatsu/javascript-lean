import ObjectStringSplitSticky
import Test262StringReplaceLibrary

/-! §§7.1.7, 22.1.3.23 and 22.2.6.14 after the receiver has been
converted to a string. Undefined limits have a distinct default.
The ordinary case performs ToString(separator) even at limit zero. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringSplit
open Objects
open Values (Datum Text Number)

inductive Separator where
  | plain (value : Datum)
  | regexp (pattern : Strings.Sticky.Pattern)
  deriving Repr, Lean.ToExpr, DecidableEq

def modulo : ArraySearch.Offset → Nat
  | .natural n => n % 4294967296
  | .negative n => (4294967296 - ((n+1) % 4294967296)) % 4294967296
  | _ => 0

def limit (d : Datum) : Option Nat := do
  if d = .undef then return 4294967295
  let .normal n ← StringScripts.codec.asNumber (.primitive d) | none
  return modulo (ArraySearch.truncate n)

inductive Limit : Datum → Nat → Prop where
  | default : Limit .undef 4294967295
  | given : d ≠ .undef → StringScripts.codec.asNumber (.primitive d) = some (.normal n) →
      Limit d (modulo (ArraySearch.truncate n))

theorem positive (ok : n < 4294967296) :
    limit (.number (.ofNat n)) = some n := by
  change some (modulo (ArraySearch.truncate (.ofNat n))) = _
  rw [(Strings.Splitting.small_limit ok).1]
  exact congrArg some (Nat.mod_eq_of_lt ok)

theorem limited (ok : limit d = some n) : Limit d n := by
  rw [limit] at ok
  split at ok
  next eq => cases eq;cases ok;exact .default
  next value =>
    obtain ⟨result,hit,rest⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal => cases rest;exact .given value hit
    | _ => cases rest

theorem Limit.bound (con : Limit d n) : n < 4294967296 := by
  cases con with
  | default => decide
  | @given d x =>
    cases ArraySearch.truncate x with
    | natural | negative => exact Nat.mod_lt _ (by decide)
    | _ => decide

def optional (d : Datum) (s : Text) := if d = .undef then none else some s

def fields (s : Text) (sep : Separator) (d : Datum) : Option (List Text) := do
  let n ← limit d
  match sep with
  | .plain v =>
    let q ← StringReplace.convert v
    return Strings.Splitting.split s (optional v q) n
  | .regexp p => return Strings.Sticky.split s p n

inductive Fields (s : Text) : Separator → Datum → List Text → Prop where
  | plain : Limit d n → StringScripts.codec.asText (.primitive v) = some (.normal q) →
      Text.Representable q → Strings.Splitting.Split s (optional v q) n out →
      Fields s (.plain v) d out
  | regexp : Limit d n → Strings.Sticky.Split s p n out → Fields s (.regexp p) d out

theorem computed (ok : fields s sep d = some out) : Fields s sep d out := by
  obtain ⟨n,hit,rest⟩ := Assign.bind_some_iff.mp ok
  cases sep with
  | regexp => cases rest;exact .regexp (limited hit) (Strings.Sticky.split_iff.mp rfl)
  | plain =>
    obtain ⟨q,read,finish⟩ := Assign.bind_some_iff.mp rest
    cases finish
    obtain ⟨val,safe⟩ := StringReplace.converted read
    exact .plain (limited hit) val safe (Strings.Splitting.split_iff.mp rfl)

end JsProof.Test262.StringSplit

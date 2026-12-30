import Test262IntlDateStringRealm

/-!
Separate the source assertion on object identity from the stronger successful ISO parse. For pairs, the Date conversion is repeated on the post-exception heap. A normal text conversion to NaN is followed by TimeClip and a fresh RangeError, in both orders.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateString
open Values Objects


open IntlDateKind (self brand)
open Intl.DateString (text)
open Intl.Endpoints (run raise)
open Intl.DateClip (method)


structure Pair (parts : Bool) (s : Text) (n : Nat) : Prop where
  before : Read parts n (first parts n)
  direct : run (method parts) brand (ops parts n) proto (first parts n) self [text s,date] =
    some (.throwValue (.object 17),second parts n)
  freshFirst : (first parts n).node 17 = none ∧ (second parts n).node 17 = some {prototype:=some proto}
  afterwards : Read parts n (second parts n)
  reverse : run (method parts) brand (ops parts n) proto (second parts n) self [date,text s] =
    some (raise proto (second parts n))
  freshSecond : (second parts n).node 18 = none ∧
    (raise proto (second parts n)).2.node 18 = some {prototype:=some proto}

theorem both (parts : Bool) (n : Nat) {s : Text} (nan : NumericText.toNumber s = some .nan) :
    Pair parts s n := by
  obtain ⟨left,right⟩ := reads parts n
  have ready : brand 11 Intl.Service.dateTime.name = true := rfl
  refine ⟨left,?_,Intl.Endpoints.fresh proto (first parts n),
    right,?_,Intl.Endpoints.fresh proto (second parts n)⟩
  · exact Intl.DateString.first (proto:=proto) ready (s:=s) nan left.measured
  · exact Intl.DateString.second ready (s:=s) nan right.measured

def One (parts : Bool) (s : Text) (n : Nat) : Prop :=
  (∀ (A : Type) now (k : Intl.DateInput.Next Nat A),
    Intl.DateInput.run brand self (ops parts n) proto now (text s) (first parts n) k =
    some (Intl.DateInput.exception proto (first parts n))) ∧
  (first parts n).node 17 = none ∧ (second parts n).node 17 = some {prototype:=some proto}

theorem one (parts : Bool) (n : Nat) {s : Text} (nan : NumericText.toNumber s = some .nan) :
    One parts s n :=
  ⟨fun _ _ _ => Intl.DateString.invalid (ops:=ops parts n) (s:=s) nan rfl ..,
    Intl.Endpoints.fresh proto (first parts n)⟩

structure PassedWith (p : Program) (n : Nat) : Prop where
  formatter : ∀ s proto, IntlDateZoned.Dispatched s proto
  iso : Dates.Canonical.Parsed p.source (.finite n)
  valid : (Dates.Epoch.finite n).Valid
  numeric : NumericText.toNumber p.source = some .nan
  ctor : Dates.Argument.Steps (ops p.parts n).conversion IntlDateKind.primitive (initial p.parts) (text p.source)
    (.normal (.finite n),(initial p.parts).heap)
  fresh : (initial p.parts).heap.node 16 = none ∧ (first p.parts n).node 16 = some {prototype:=some 13}
  stored : (world p.parts n).internal 16 = some (.finite n)
  compare : Identity.same date (.primitive (.number .nan)) = false
  call : if p.range then Pair p.parts p.source n else One p.parts p.source n

def Passed (p : Program) : Prop := ∃ n, PassedWith p n

theorem verified {p} (ok : verify p = true) : Passed p := by
  obtain ⟨n,iso,nan⟩ := verifiedSource ok
  obtain ⟨fresh,created,slot,_,different⟩ :=
    Intl.DateString.allocated (initial p.parts) 13 (.finite n)
  refine ⟨n,IntlDateZoned.dispatched,iso,iso.valid,nan,Intl.DateString.constructed iso ..,
    ⟨fresh,created⟩,slot,different,?_⟩
  cases p.range
  · exact one _ _ nan
  · exact both _ _ nan

end JsProof.Test262.IntlDateString

import Test262StringCaseFallbackCall

/-! A second expression re-invokes the method to measure the length.
A throwing initializer instead transfers to the catch environment.
Both paths retain the heap of the last executed conversion. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCaseFallback
open Objects
open Values (Text Number Datum)
open StringScripts (World)
open StringSplitOrder (Methods)

def finish (p : Program) (h : World) (ms : Methods) : Goal → Option World
  | .value expected n => do
    let (.ok actual,t) ← invoke p ms h | none
    if actual = expected then
      let (.ok next,z) ← invoke p ms t | none
      if (Number.ofNat next.length).strictEqual (.ofNat n) then return z else none
    else none
  | .caught result binder expected => do
    let (.error (.thrown (.primitive (.text actual))),z) ← invoke p ms h | none
    if actual = expected ∧ z.extra.read result = some .undef ∧ z.extra.read binder = none then
      return z
    else none

inductive Finished (p : Program) (h : World) (ms : Methods) : Goal → World → Prop where
  | value : Returned p ms h s t → Harness.strict (.text s) (.text s) = true →
      Returned p ms t second z →
      (Datum.text second).read (.length false) = (Datum.number (.ofNat second.length)).out →
      Harness.strict (.number (.ofNat second.length)) (.number (.ofNat n)) = true →
      Finished p h ms (.value s n) z
  | caught : Threw p ms h msg z → z.extra.read result = some .undef →
      ((StringCast.Frame.mk z []).write binder (.primitive (.text msg))).heap.extra.read
        binder = some (.primitive (.text msg)) →
      Harness.strict (.text msg) (.text msg) = true → z.extra.read binder = none →
      Finished p h ms (.caught result binder msg) z

theorem finished (ok : finish p h ms g = some final) : Finished p h ms g final := by
  cases g with
  | value expected n =>
    obtain ⟨one,first,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next actual t =>
      split at rest
      next eq =>
        subst actual
        obtain ⟨two,second,done⟩ := Assign.bind_some_iff.mp rest
        split at done
        next lengthText z =>
          split at done
          next yes =>
            cases done
            exact .value (returned first) (decide_eq_true rfl) (returned second) rfl yes
          next => cases done
        next => cases done
      next => cases rest
    next => cases rest
  | caught result binder expected =>
    obtain ⟨one,first,done⟩ := Assign.bind_some_iff.mp ok
    split at done
    next actual z =>
      split at done
      next yes =>
        cases done
        rw [yes.1] at first
        exact .caught (threw first) yes.2.1 (StringCast.read_back _ _ _) (decide_eq_true rfl) yes.2.2
      next => cases done
    next => cases done

def run (p : Program) : Option World := do
  let (h,ms) ← p.prepare
  finish p h ms p.goal

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  StringGuard.Listed (StringCase.method p.direction) ∧
    ∃ h ms z, Prepared p h ms ∧ Finished p h ms p.goal z

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  cases hit : run p with
  | none => rw [check,hit] at ok;cases ok
  | some final =>
    obtain ⟨⟨h,ms⟩,setup,done⟩ := Assign.bind_some_iff.mp hit
    exact ⟨StringGuard.listed _,h,ms,final,prepared setup,finished done⟩

end JsProof.Test262.StringCaseFallback

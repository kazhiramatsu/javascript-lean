import ObjectStringNormalize
import ObjectStringEntrance

/-! ECMA-262 (2025) §22.1.3.15. RequireObjectCoercible, receiver
conversion and form conversion precede Unicode processing. Either
early failure keeps the heap of that conversion. Excessive string
length or exhausted decomposition fuel is unsupported. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Normalization
open Values (Text)
open Entrance (Form)

variable {S : Type} {ops : Ops S} {h u t : Heap S} {v : Value} {arg : Option Value}
  {s w : Text} {selected : Option Form} {n : Nat}

def complete (fuel : Nat) : Entrance.Continue S Text := fun subject selected h =>
  (normalize fuel (selected.getD .nfc) subject).bind fun out =>
    if out.length ≤ 9007199254740991 then some (.ok out,h) else none

def run (fuel : Nat) (ops : Ops S) (h : Heap S) (v : Value) (arg : Option Value) :=
  Entrance.execute ops h v arg (complete fuel)

def Normal (ops : Ops S) (h : Heap S) (v : Value) (arg : Option Value) (w : Text) (t : Heap S) :=
  ∃ s selected, Entrance.Ran ops h v arg (.ready s selected) t ∧ Text.Representable s ∧
    Normalized (selected.getD .nfc) s w ∧ Text.Representable w

theorem second_preserves (hit : Entrance.Second ops u s arg (.ready w selected) t) :
    s = w := by
  generalize eq : Entrance.Result.ready w selected = res at hit
  cases hit with
  | plain | default => cases eq;rfl
  | @present value c _ _ _ =>
    cases c with
    | typeError | throwValue => cases eq
    | normal text =>
      rw [Entrance.finish] at eq
      split at eq
      next => cases eq
      next => cases eq;rfl

theorem ready_valid (hit : Entrance.Ran ops h v arg (.ready s selected) t) :
    Text.Representable s := by
  cases hit with
  | receiver _ cast second =>
    rw [← second_preserves second]
    exact representable (coerce_iff.mpr cast)

theorem sound (hit : run n ops h v arg = some (.ok w,t)) : Normal ops h v arg w t := by
  obtain ⟨⟨res,u⟩,start,done⟩ := Assign.bind_some_iff.mp hit
  cases res with
  | stop => cases done
  | ready s f =>
    change complete n s f u = _ at done
    obtain ⟨out,mapped,endEq⟩ := Assign.bind_some_iff.mp done
    split at endEq
    next small =>
      cases endEq
      have read := Entrance.run_iff.mp start
      have valid := ready_valid read
      exact ⟨s,f,read,valid,normalized mapped,(normalized mapped).valid valid.1,small⟩
    next => cases endEq

theorem Normal.eventually (ok : Normal ops h v arg w t) :
    ∃ n, ∀ fuel ≥ n, run fuel ops h v arg = some (.ok w,t) := by
  obtain ⟨s,f,hit,_,mapped,_,bound⟩ := ok
  obtain ⟨n,all⟩ := mapped.eventually
  refine ⟨n,fun fuel big => ?_⟩
  rw [run,Entrance.execute,Entrance.run_iff.mpr hit]
  change complete fuel s f t = _
  rw [complete,all fuel big]
  exact ite_eq_left bound

theorem normal_iff : (∃ n, run n ops h v arg = some (.ok w,t)) ↔ Normal ops h v arg w t := by
  constructor
  · rintro ⟨n,hit⟩
    exact sound hit
  · intro ok
    obtain ⟨n,all⟩ := ok.eventually
    exact ⟨n,all n (Nat.le_refl _)⟩

theorem failure_iff :
    run n ops h v arg = some (.error error,t) ↔ Entrance.Stopped ops h v arg error t := by
  constructor
  · intro ok
    obtain ⟨⟨res,u⟩,start,done⟩ := Assign.bind_some_iff.mp ok
    cases res with
    | stop => cases done;exact Entrance.stopped_iff.mpr (Entrance.run_iff.mp start)
    | ready s f =>
      change complete n s f u = _ at done
      obtain ⟨out,_,endEq⟩ := Assign.bind_some_iff.mp done
      split at endEq <;> cases endEq
  · intro stopped
    exact stopped _ _

theorem Normal.unique (x : Normal ops h v arg s u) (y : Normal ops h v arg w t) :
    s = w ∧ u = t := by
  obtain ⟨a,left⟩ := x.eventually
  obtain ⟨b,right⟩ := y.eventually
  have eq := (left (a+b) (Nat.le_add_right _ _)).symm.trans (right (a+b) (Nat.le_add_left _ _))
  cases eq
  exact ⟨rfl,rfl⟩

end JsProof.Objects.Strings.Normalization

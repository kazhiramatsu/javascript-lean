import ObjectStringCase
import ObjectStringEntrance

/-! The two casing intrinsics share an optional-effect receiver
conversion. Errors preserve its heap and bypass all casing work.
A successful result must fit the ECMAScript String length bound. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Casing
open Values (Text)
variable {S : Type} {ops : Ops S} {h t : Heap S} {v : Value} {d : Direction} {s w : Text}

def finish (d : Direction) : Entrance.Continue S Text := fun s _ h =>
  let out := transform d s
  if out.length ≤ 9007199254740991 then some (.ok out,h) else none

def run (d : Direction) (ops : Ops S) (h : Heap S) (v : Value) :=
  Entrance.execute ops h v none (finish d)

def Normal (d : Direction) (ops : Ops S) (h : Heap S) (v : Value) (w : Text) (t : Heap S) :=
  nullish v = false ∧ ∃ s, Coerced ops h v .string ops.codec.asText (.normal s,t) ∧
    Text.Representable s ∧ Transformed d s w ∧ Text.Representable w

theorem normal_iff : run d ops h v = some (.ok w,t) ↔ Normal d ops h v w t := by
  constructor
  · intro ok
    obtain ⟨⟨res,u⟩,start,done⟩ := Assign.bind_some_iff.mp ok
    cases Entrance.run_iff.mp start with
    | required | invalid | thrown => cases done
    | receiver yes cast form =>
      cases form with
      | plain =>
        dsimp only [finish] at done
        split at done
        next small =>
          cases done
          have valid := representable (coerce_iff.mpr cast)
          exact ⟨yes,_,cast,valid,transform_iff.mp rfl,
            (transform_iff.mp rfl).valid valid.1,small⟩
        next => cases done
  · rintro ⟨yes,s,cast,_,mapped,_,bound⟩
    have ok := Entrance.run_iff.mpr (Entrance.Ran.receiver yes cast .plain)
    rw [run,Entrance.execute,ok]
    change finish d s none t = _
    rw [finish,transform_iff.mpr mapped]
    exact ite_eq_left bound

theorem failure_iff :
    run d ops h v = some (.error error,t) ↔ Entrance.Stopped ops h v none error t := by
  constructor
  · intro ok
    obtain ⟨⟨res,u⟩,start,done⟩ := Assign.bind_some_iff.mp ok
    cases res with
    | stop => cases done;exact Entrance.stopped_iff.mpr (Entrance.run_iff.mp start)
    | ready =>
      dsimp only [finish] at done
      split at done <;> cases done
  · intro stopped
    exact stopped _ _

def Direct (d : Direction) (s w : Text) :=
  Text.Representable s ∧ Transformed d s w ∧ Text.Representable w

def check (d : Direction) (s w : Text) :=
  allowed s && decide (transform d s = w) && decide (w.length ≤ 9007199254740991)

theorem check_iff : check d s w = true ↔ Direct d s w := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,allowed_iff,decide_eq_true_eq,
    transform_iff,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.1.2.valid h.1.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2.2⟩⟩

theorem Direct.runs (ok : Direct d s w) (ops : Ops S) (h : Heap S) :
    run d ops h (.primitive (.text s)) = some (.ok w,h) := by
  refine normal_iff.mpr ⟨rfl,s,.value (Conversion.Exotic.run_iff.mp rfl) ?_,ok⟩
  change (if allowed s then some (Completion.normal s) else none) = _
  exact ite_eq_left (allowed_iff.mpr ok.1)

end JsProof.Objects.Strings.Casing

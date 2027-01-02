import JModelImmutableMachine
import ObjectBufferLockSlice

/-!
Capture the original length before either boundary conversion. The lower
and upper programs can independently throw or change the receiver. The
last check uses the receiver left by the second conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableWindowGate
open Test262 Objects Objects.Buffers Objects.Buffers.Lock
open Objects.Buffers.Lock.Window
open Flow.Linear (Code effect)
open AsyncMachine (Ends)

abbrev ConvertPlan (S : Type) := Code (Buffer × S) (Except Fault (Option Values.Number))

def Implements (p : ConvertPlan S) (k : Hook S) :=
  ∀ b s, effect p (b,s) = k b s

def call (first last : ConvertPlan S) : Code (Buffer × S) Window.Result :=
  .read fun (b,_) => match Lock.enter .slice (some b) with
  | .denied reason => .done (.error (refusal reason))
  | .bounds n =>
    first.bind fun
      | .error e => .done (.error e)
      | .ok a =>
        last.bind fun
          | .error e => .done (.error e)
          | .ok z =>
            .read fun (v,_) => Flow.Linear.fetch (finish v (bounds n a z)) .done
  | _ => .blocked "invalid slice receiver"

variable {S : Type} {p q : ConvertPlan S} {a z : Hook S}
  {s u : S} {b t : Buffer} {r : Window.Result}

def suppliedBy (a : Hook S) : ConvertPlan S :=
  .action (fun (b,s) => a b s) "slice argument"

theorem hook (a : Hook S) : Implements (suppliedBy a) a :=
  fun _ _ => Flow.Linear.action _ _ _

theorem effect_eq (low : Implements p a) (high : Implements q z) (b : Buffer) (s : S) :
    effect (call p q) (b,s) = slice b a z s := by
  rw [call,effect,slice]
  dsimp only
  cases Lock.enter .slice (some b) with
  | bounds n =>
    rw [Flow.Linear.sequence,low]
    cases a b s with
    | none => rfl
    | some row =>
      obtain ⟨v,t,u⟩ := row
      cases v with
      | error => rfl
      | ok l =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [Flow.Linear.sequence,high]
        cases z t u with
        | none => rfl
        | some second =>
          obtain ⟨endVal,c,w⟩ := second
          cases endVal with
          | error => rfl
          | ok h =>
            dsimp only [Option.bind_eq_bind,Option.bind,effect]
            cases finish c (bounds n l h) <;> rfl
  | _ => rfl

theorem trace (low : Implements p a) (high : Implements q z) :
    Ends (call p q) (b,s) r (t,u) ↔ Sliced b a z s (r,t,u) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,effect_eq low high,slice_iff]

theorem complete (low : Implements p a) (high : Implements q z)
    (run : Ends (call p q) (b,s) (.ok v) (t,u)) :
    ∃ n first mid log last,
      Entered .slice (some b) (.bounds n) ∧
      Ends p (b,s) (.ok first) (mid,log) ∧ Ends q (mid,log) (.ok last) (t,u) ∧
      v = Slice.interval n (first.getD .nan) last ∧
      (bounds n first last).last ≤ t.slots.size := by
  obtain ⟨n,first,mid,log,last,entry,start,stop,checks⟩ :=
    ((trace low high).mp run).success
  exact ⟨n,first,mid,log,last,entry,AsyncMachine.relation.mpr
    (Flow.Linear.runs_iff.mpr ((low b s).trans start)),AsyncMachine.relation.mpr
    (Flow.Linear.runs_iff.mpr ((high mid log).trans stop)),checks⟩

end JsProof.JSCert.Registered.ImmutableWindowGate

import FlowCallbackTrace
import FlowStable

/-!
Every representable exit of a primitive or preparation action can be
reproduced by the Test262 operation table. No assumption is made about
unreached callbacks or about the purity of invoked code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback
open Observation (Reflects reflect_observe Stable)
open Objects.ArrayCallback (Ops Progress Control)

def inflate (m : Module) (s : World) (fuel : Nat) (l : Loop) : Model :=
  ⟨opsFor m s fuel,l.request,l.receiver,l.length,l.target⟩

theorem roundTrip (m : Module) (s : World) (n : Nat) (l : Loop) :
    view (inflate m s n l) = l := rfl

namespace Back
variable (m : Module) (s : World)

theorem box (v : Val) :
    Reflects m s (Callback.box v)
      (fun n h => Objects.ArraySearch.toObject (opsFor m s n).base h v) (fun _ => id) := by
  cases v with
  | object i => exact .pure fun _ => rfl
  | symbol i => exact reflect_observe (Stable.box _ _) _
  | primitive d =>
    cases d with
    | null | undef => exact .typeError
    | _ => exact reflect_observe (Stable.box _ _) _

theorem readAt (i : Nat) (k : Key) :
    Reflects m s (Act.readAt m i k) (fun n h => (opsFor m s n).base.get h i k) (fun _ => id) :=
  reflect_observe (Stable.get m i k) s

theorem has (i : Nat) (k : Key) :
    Reflects m s (Callback.has i k) (fun n h => (opsFor m s n).base.has h i k) (fun _ => id) :=
  reflect_observe (Stable.has m i k) s

theorem convert (v : Val) :
    Reflects m s (Callback.convert v) (fun n h => (opsFor m s n).base.convert h v)
      (fun _ => id) := reflect_observe (Stable.convert m v) s

theorem allocate (i len : Nat) :
    Reflects m s (Callback.allocate m i len) (fun n h => (opsFor m s n).allocate h i len)
      (fun _ => id) := reflect_observe (Stable.allocate m i len) s

theorem create (i k : Nat) (v : Val) :
    Reflects m s (ArrayStore.create i k v) (fun n h => (opsFor m s n).create h i k v)
      (fun _ => id) := reflect_observe (Stable.create m i k v) s

theorem invoke (call : Objects.ArrayCallback.Invocation) :
    Reflects m s (Callback.invoke call) (fun n h => (opsFor m s n).invoke h call)
      (fun _ => id) := reflect_observe (Stable.invoke m _ _ _) s

theorem ready (r : Input) (i len : Nat) :
    Reflects m s (Callback.ready m r i len)
      (fun n h => Objects.ArrayCallback.ready (opsFor m s n) r i len h) (inflate m s) := by
  have ok (n : Nat) (h : Heap) : (opsFor m s n).callable h r.callback = callable m h r.callback := rfl
  rw [Callback.ready]
  intro h res u ran
  rw [Runs.read_iff,Algorithm.select] at ran
  dsimp only at ran
  split at ran
  · next yes =>
    cases hit : r.method.allocation len with
    | none =>
      rw [hit] at ran
      obtain ⟨eq,rfl⟩ := Runs.done_iff.mp ran
      cases res <;> cases eq
      refine ⟨rfl,0,fun n _ => ?_⟩
      dsimp only
      rw [Objects.ArrayCallback.ready,ok,ite_eq_left yes,hit]
      rfl
    | some size =>
      rw [hit] at ran
      have build := (allocate m s i size).map
        (cont := fun a => (⟨r,i,len,some a⟩ : Loop))
        (next := fun n a => (⟨opsFor m s n,r,i,len,some a⟩ : Model))
        (g := inflate m s) (fun _ _ => rfl)
      obtain ⟨eq,bound,later⟩ := build _ _ _ ran
      refine ⟨eq,bound,fun n large => ?_⟩
      dsimp only
      rw [Objects.ArrayCallback.ready,ok,ite_eq_left yes,hit]
      exact later n large
  · next no =>
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp ran
    cases res <;> cases eq
    refine ⟨rfl,0,fun n _ => ?_⟩
    dsimp only
    rw [Objects.ArrayCallback.ready,ok,ite_eq_right no]
    rfl

theorem prepare (r : Input) :
    Reflects m s (Callback.prepare m r)
      (fun n h => Objects.ArrayCallback.prepare (opsFor m s n) h r) (inflate m s) := by
  rw [Callback.prepare_eq]
  unfold Objects.ArrayCallback.prepare
  refine (box m s _).bind fun i => ?_
  refine (readAt m s i _).bind fun size => ?_
  refine (convert m s size).bind fun value => ?_
  exact ready m s r i (Objects.ArraySearch.toLength value)

theorem read (i : Nat) (k : Key) :
    Reflects m s (Callback.read m i k)
      (fun n h => Objects.ArraySearch.read (opsFor m s n).base h i k) (fun _ => id) :=
  (readAt m s i k).map fun _ _ => rfl

theorem probe (l : Loop) (k : Nat) :
    Reflects m s (l.probe m k)
      (fun n h => (inflate m s n l).probe h k) (fun _ => id) := by
  delta Loop.probe Algorithm.probe Objects.ArrayCallback.Loop.probe Objects.ArraySearch.probe
  dsimp only [inflate, Objects.ArrayCallback.Loop.method, Loop.method]
  cases l.request.method.probe with
  | includes => exact read m s _ _
  | indexOf | lastIndexOf =>
    refine (has m s _ _).bind fun hit => ?_
    cases hit with
    | true => exact read m s _ _
    | false => exact .pure fun _ => rfl

theorem store (l : Loop) (k : Nat) (x : Val) (p : Progress) :
    Reflects m s (l.store k x p) (fun n h => (inflate m s n l).store h k x p) (fun _ => id) := by
  unfold Loop.store Algorithm.store Objects.ArrayCallback.Loop.store
  dsimp only [inflate]
  cases l.target with
  | none => intro _ _ _ impossible; cases impossible
  | some i => exact (create m s i k x).map fun _ _ => rfl

theorem result (l : Loop) (p : Progress) (k : Nat) (x a : Val) :
    Reflects m s (l.result p k x a)
      (fun n h => (inflate m s n l).result h p k x a) (fun _ => id) := by
  rw [Loop.result,Algorithm.result,← truth_same]
  delta Objects.ArrayCallback.Loop.result
  dsimp only [inflate,Objects.ArrayCallback.Loop.method,Loop.method]
  cases l.request.method with
  | map => exact store m s l k a p
  | filter =>
    cases Objects.ArrayCallback.truth a with
    | true => exact store m s l _ _ _
    | false => exact .pure fun _ => rfl
  | _ => exact .pure fun _ => rfl

theorem present (l : Loop) (p : Progress) (k : Nat) (x : Val) :
    Reflects m s (l.present p k x)
      (fun n h => (inflate m s n l).present h p k x) (fun _ => id) := by
  rw [Loop.present,Algorithm.present]
  delta Objects.ArrayCallback.Loop.present
  change Reflects _ _ _ (fun n h => match l.callFor p k x with
    | none => some (.normal (.more {p with accumulator := some x}),h)
    | some call => ((opsFor m s n).invoke h call).bind fun out =>
        out.bind fun answer t => (inflate m s n l).result t p k x answer) _
  cases l.callFor p k x with
  | none => exact .pure fun _ => rfl
  | some call => exact (invoke m s call).bind fun a => result m s l p k x a

end Back
end JsProof.Flow.Callback

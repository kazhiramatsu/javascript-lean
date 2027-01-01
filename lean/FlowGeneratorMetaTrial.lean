import FlowGeneratorMetaThrow

/-!
Resolve the selected method on a freshly created iterator. A test that
catches an error may also allocate an earlier marker. Compare the two
identities after the failed construction and propagate the same error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorMetaComposition
open Values (Datum)
open Objects (ObjectId Object Key Descriptor)
open GeneratorMeta (World V Seen Term Role Frame Body Field Command Event Probe Trial)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open GeneratorMeta (Raised Method)

def marker (catching : Bool) : Code (Option ObjectId) :=
  if catching then (fresh .partialObject {}).bind fun id => .done (some id)
  else .done none

def attempt (m : Method) (expected : Option ObjectId) : V → Code Raised
  | .object it =>
    .read fun s => fetch (s.select it m) fun selected =>
      (notConstructor selected).bind fun r =>
        insist (expected != some r.error) (.done r)
  | _ => .blocked "iterator expected"

def newMethod (f : String) (m : Method) (catching : Bool) : Code Raised :=
  (generator f {}).bind fun i =>
    (marker catching).bind fun expected =>
      (invoke i none []).bind (attempt m expected)

def atObject {A : Type} (x : String) (k : ObjectId → Code A) : Code A :=
  .read fun s => fetch (s.read x) fun
    | .object i => k i
    | _ => .blocked "object binding required"

def trial : Trial → Code Raised
  | .construct x _ _ => atObject x notConstructor
  | .noncallable x => atObject x fun i =>
      .read fun s => insist (!(s.role i).callable) (fail (.nonCallable i))
  | .restricted x k write => atObject x fun i => restricted i k write
  | .badReceiver x m receiver arg => atObject x fun i =>
      .read fun s => fetch (s.select i m) fun _ =>
        (eval "" receiver).bind fun r => invalid m r arg
  | .method f _ m recover => newMethod f m recover.isSome

theorem marker_eq (catching : Bool) (s : World) :
    effect (marker catching) s = some (if catching then
        let (j,t) := s.fresh .partialObject {}
        (some j,t)
      else (none,s)) := by
  cases catching <;> rfl

theorem attempt_eq (m : Method) (expected : Option ObjectId) (v : V) (s : World) :
    effect (attempt m expected v) s = (do
      let .object it := v | none
      let selected ← s.select it m
      let r ← s.constructError selected
      GeneratorMeta.rethrow expected r).map raised := by
  cases v with
  | object it =>
    rw [attempt,effect]
    dsimp only
    rcases s.select it m with _|selected
    · rfl
    rw [fetch,Flow.Linear.sequence,notConstructor_eq]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rcases s.constructError selected with _|r
    · rfl
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind,GeneratorMeta.rethrow,raised]
    cases (expected != some r.error) <;> rfl
  | _ => rfl

theorem newMethod_eq (f : String) (m : Method) (catching : Bool) (s : World) :
    effect (newMethod f m catching) s = (s.newMethod f m catching).map raised := by
  rw [newMethod,Flow.Linear.sequence,generator_eq,World.newMethod]
  generalize s.generator f {} = created
  obtain ⟨i,t⟩ := created
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.sequence,marker_eq]
  generalize (if catching then
      let (j,u) := t.fresh .partialObject {}
      (some j,u)
    else (none,t)) = item
  obtain ⟨expected,u⟩ := item
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.sequence,invoke_eq]
  rcases u.apply i none [] with _|⟨v,last⟩
  · rfl
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [attempt_eq]
  cases v <;> rfl

theorem trial_eq (q : Trial) (s : World) : effect (trial q) s = (q.run s).map raised := by
  cases q with
  | construct x =>
    rw [trial,atObject,effect,Trial.run]
    rcases s.read x with _|v
    · rfl
    cases v with
    | object i => exact notConstructor_eq i s
    | _ => rfl
  | noncallable x =>
    rw [trial,atObject,effect,Trial.run]
    rcases s.read x with _|v
    · rfl
    cases v with
    | object i =>
      dsimp only [fetch,effect,Option.bind_eq_bind,Option.bind]
      cases (!(s.role i).callable) <;> rfl
    | _ => rfl
  | restricted x k write =>
    rw [trial,atObject,effect,Trial.run]
    rcases s.read x with _|v
    · rfl
    cases v with
    | object i => exact restricted_eq i k write s
    | _ => rfl
  | badReceiver x m receiver arg =>
    rw [trial,atObject,effect,Trial.run]
    rcases s.read x with _|v
    · rfl
    cases v with
    | object i =>
      dsimp only [fetch,effect,Option.bind_eq_bind,Option.bind]
      rcases s.select i m with _|id
      · rfl
      dsimp only
      rw [Flow.Linear.sequence,eval_eq]
      rcases receiver.eval s "" with _|⟨r,t⟩
      · rfl
      exact invalid_eq m r arg t
    | _ => rfl
  | method f _ m recover => exact newMethod_eq _ _ _ _

theorem trial_iff {q : Trial} {s t : World} {r : Raised} :
    Runs machine (trial q) s r t ↔ q.run s = some r ∧ t = r.final := by
  rw [Flow.Linear.runs_iff,trial_eq]
  cases q.run s with
  | none => exact ⟨fun h => (by cases h),fun h => by cases h.1⟩
  | some x =>
    rw [Option.map_some,Option.some.injEq,raised,Prod.mk.injEq,Option.some.injEq]
    exact ⟨fun ⟨eq,fin⟩ => by cases eq; exact ⟨rfl,fin.symm⟩,
      fun ⟨eq,fin⟩ => by cases eq; exact ⟨rfl,fin.symm⟩⟩

end JsProof.Test262.GeneratorMetaComposition

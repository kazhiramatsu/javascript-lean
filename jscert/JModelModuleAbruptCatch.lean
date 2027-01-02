import JModelModuleAbruptBoundary

/-!
Both assertions use their own expected constructor. The second starts
with the heap produced by the first catch, including the getter side
effect and its allocated error object. No reset is allowed in between.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AbruptCatch
open Test262 Test262.DynamicArgumentAbrupt
open DynamicOption.Interrupt (Store)
open Flow (Runs)
open Flow.Linear (machine effect fetch insist)
open AbruptBoundary (Code toGetter getter_eq toReference reference_eq)

def setup (p : Subject) : Code Runtime.State :=
  let init := Runtime.instantiate [declaration p]
  insist init.error.isNone <|
    fetch (Runtime.initializeSlot init.state (declaration p) .opaqueObject) fun done =>
      insist done.error.isNone (.done done.state)

theorem setup_eq (p : Subject) (s : Store) (h : Heap) :
    effect (setup p) (s,h) = (prepare p).map (fun env => (env,s,h)) := by
  rw [setup,prepare]
  dsimp only
  cases (Runtime.instantiate [declaration p]).error with
  | some => rfl
  | none =>
    cases Runtime.initializeSlot (Runtime.instantiate [declaration p]).state
        (declaration p) .opaqueObject with
    | none => rfl
    | some done =>
      obtain ⟨st,error⟩ := done
      cases error <;> rfl

def accept (p : Subject) (expected : Nat) : DynamicOption.Interrupt.Result → Code Unit
  | .abrupt (.error (.object i)) =>
    .read fun (s,h) =>
      fetch (Objects.get (calls p.message) h i DynamicOption.constructorKey (.object i) 2) fun
      | (.normal (.object id),t) =>
        insist (decide (id = expected)) (.write (s,t) (.done ()))
      | _ => .blocked "error constructor lookup failed"
  | _ => .blocked "not an abrupt object completion"

theorem accept_eq (p : Subject) (expected : Nat) (r : DynamicOption.Interrupt.Result)
    (s : Store) (h : Heap) :
    effect (accept p expected r) (s,h) =
      (catches p expected (r,s,h)).map (fun st => ((),st)) := by
  cases r with
  | normal => rfl
  | abrupt e =>
    cases e with
    | error v =>
      cases v with
      | object i =>
        rw [accept,effect,catches]
        dsimp only
        cases Objects.get (calls p.message) h i DynamicOption.constructorKey (.object i) 2 with
        | none => rfl
        | some x =>
          obtain ⟨r,t⟩ := x
          cases r with
          | normal v =>
            cases v with
            | object id =>
              dsimp only [fetch,insist,Option.bind_eq_bind,Option.bind_some,guard]
              by_cases eq : id = expected
              · rw [ite_eq_left (decide_eq_true eq),ite_eq_left eq]
                rfl
              · rw [ite_eq_right (fun h => eq (of_decide_eq_true h)),ite_eq_right eq]
                rfl
            | _ => rfl
          | _ => rfl
      | _ => rfl
    | _ => rfl

def execute (p : Subject) : Code Values.Datum :=
  (setup p).bind fun env =>
    (toGetter p env).bind fun getter =>
      (accept p 4 getter).bind fun _ =>
        (toReference p env).bind fun missing =>
          (accept p 5 missing).bind fun _ => .done .undef

theorem execute_eq (p : Subject) (s : Store) :
    effect (execute p) (s,realm p) = DynamicArgumentAbrupt.run p s := by
  rw [execute,Flow.Linear.sequence,setup_eq,DynamicArgumentAbrupt.run]
  cases prepare p with
  | none => rfl
  | some env =>
    rw [Option.map_some,Option.bind_eq_bind,Option.bind_some,Flow.Linear.sequence,getter_eq]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases first p env s with
    | none => rfl
    | some r =>
      obtain ⟨a,b,c⟩ := r
      rw [Option.bind_some,Flow.Linear.sequence,accept_eq]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases catches p 4 (a,b,c) with
      | none => rfl
      | some st =>
        obtain ⟨b,c⟩ := st
        rw [Option.map_some,Option.bind_some,Flow.Linear.sequence,reference_eq]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases second p env b c with
        | none => rfl
        | some r =>
          obtain ⟨a,b,c⟩ := r
          rw [Option.bind_some,Flow.Linear.sequence,accept_eq]
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          cases catches p 5 (a,b,c) with
          | none => rfl
          | some st => cases st; rfl

theorem execute_iff {p : Subject} {s t : Store} {v : Values.Datum} {h : Heap} :
    Runs machine (execute p) (s,realm p) v (t,h) ↔ DynamicArgumentAbrupt.run p s = some (v,t,h) := by
  rw [Flow.Linear.runs_iff,execute_eq]

end JsProof.JSCert.Registered.AbruptCatch

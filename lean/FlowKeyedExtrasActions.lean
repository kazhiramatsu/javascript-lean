import FlowKeyedExtrasCreate

/-!
Compose request commands with dynamic and bound constant creation.
Every host permitting the empty Function call reaches the very same
post-state. Repeated capture rounds keep the same variable environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedExtrasComposition
open Values Objects Flow.Linear KeyedExtras
open GeneratorMeta (V key guarded unpack repack)
open KeyedRequest (State Cmd)
open KeyedTable (Leaf)
open KeyedGate (Trace)
variable {s t : KeyedRequest.State} {host : Host} {site : Site} {ctor : Creation}
  {fn : V} {code rest : List KeyedExtras.Action} {p : KeyedExtras.Program}
  {use : Use} {strict : Bool}


def command (host : Host) : KeyedExtras.Action → Plan Unit
  | .plain c => KeyedRequestComposition.command c
  | .create p => invoke host p

def actions (host : Host) := KeyedSchedule.schedule (command host)

theorem actions_eq : store (actions host code) s = KeyedExtras.actions host s code := by
  apply KeyedSchedule.execute_eq (KeyedExtras.run host) _ (fun _ => rfl) (fun _ _ _ => rfl)
  intro z c
  cases c with
  | plain => exact KeyedRequestComposition.command_eq ..
  | create => exact invoke_eq ..

theorem actions_append :
    Trace (actions host (code ++ rest)) s () t ↔
      ∃ u, Trace (actions host code) s () u ∧ Trace (actions host rest) u () t :=
  KeyedSchedule.append

theorem actions_iff : Trace (actions host code) s () t ↔ Executed host s code t := by
  induction code generalizing s with
  | nil =>
    constructor
    · intro ok;cases (KeyedSchedule.finish.mp ok).2;exact .nil
    · intro did;cases did;exact KeyedSchedule.finish.mpr ⟨rfl,rfl⟩
  | cons cmd tail ih =>
    change Trace ((command host cmd).bind fun _ => actions host tail) s () t ↔ _
    rw [KeyedSchedule.joined]
    constructor
    · rintro ⟨⟨⟩,_,first,rest⟩
      cases cmd with
      | plain => exact .plain (KeyedRequestComposition.command_iff.mp first) (ih.mp rest)
      | create => exact .create (invoked.mp first) (ih.mp rest)
    · intro did
      cases did with
      | plain step tail => exact ⟨(),_,KeyedRequestComposition.command_iff.mpr step,ih.mpr tail⟩
      | create step tail => exact ⟨(),_,invoked.mpr step,ih.mpr tail⟩

theorem host_transfer {other : Host} (ran : Trace (actions host code) s () t)
    (allow : other [] [] false = true) : Trace (actions other code) s () t := by
  rw [Trace,store_trace,actions_eq] at ran
  exact actions_iff.mpr (action_sound ran allow)

def forms (code : List KeyedExtras.Action) : Query.Op Unit :=
  (isolate {} (actions emptyOnly code)).bind fun _ => .done ()

theorem forms_eq : Query.eval (forms code) = KeyedExtras.forms code := by
  rw [forms,Query.bind,Query.run,store_effect,actions_eq,KeyedExtras.forms]
  cases KeyedExtras.actions emptyOnly {} code <;> rfl

theorem forms_iff : Query.eval (forms code) = some () ↔ Generated code := by
  rw [forms_eq]
  refine ⟨forms_sound,?_⟩
  rintro ⟨z,each⟩
  have ran := actions_iff.mpr (each emptyOnly rfl)
  rw [Trace,store_trace,actions_eq] at ran
  exact repack ran rfl

def loop (p : Capture) := KeyedSchedule.schedule fun d =>
  KeyedRequestComposition.scriptPlan (turn p d)

theorem loop_eq {a : Capture} {ds : List Datum} :
    store (loop a ds) s = KeyedExtras.loop a s ds :=
  KeyedSchedule.execute_eq (fun state d => KeyedRequest.execute state (turn a d))
    (KeyedExtras.loop a) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => KeyedRequestComposition.run_eq)

theorem loop_iff {a : Capture} {ds : List Datum} :
    Trace (loop a ds) s () t ↔ Looped a s ds t := by
  rw [Trace,store_trace,loop_eq,KeyedExtras.loop_iff]

theorem loop_append {a : Capture} {ds more : List Datum} :
    Trace (loop a (ds ++ more)) s () t ↔
      ∃ u, Trace (loop a ds) s () u ∧ Trace (loop a more) u () t :=
  KeyedSchedule.append

def capture (a : Capture) : Query.Op Unit :=
  (isolate {} (KeyedRequestComposition.scriptPlan (setup a))).bind fun (_,u) =>
  (isolate u (loop a a.inputs)).bind fun _ => .done ()

theorem capture_eq (a : Capture) : Query.eval (capture a) = KeyedExtras.capture a := by
  rw [capture,Query.bind,Query.run,store_effect,KeyedRequestComposition.run_eq,KeyedExtras.capture]
  cases KeyedRequest.execute {} (setup a) with
  | none => rfl
  | some u =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [Query.bind,Query.run,store_effect,loop_eq]
    cases KeyedExtras.loop a u a.inputs <;> rfl

end JsProof.Test262.KeyedExtrasComposition

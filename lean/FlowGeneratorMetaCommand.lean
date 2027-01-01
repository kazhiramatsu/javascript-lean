import FlowGeneratorMetaTrial

/-!
The tested function or object is evaluated at its actual command site.
Declaration and assignment preserve the identity that evaluation allocated.
Assertions emit an event only after checking the corresponding result.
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

open GeneratorMeta (flag Raised)

def save (declare : Bool) (x : String) (v : V) : Code (List Event) :=
  .read fun s =>
    fetch (if declare then s.bind x v else s.assign x v) fun t => .write t (.done [])

def define (x : String) (star : Bool) (b : Body) : Code (List Event) :=
  (if star then generator x {body := b} else ordinary x).bind fun i =>
    save true x (.object i)

def replace (x : String) (d : Datum) : Code (List Event) :=
  atObject x fun i => .read fun s => fetch (s.change i d) fun t => .write t (.done [])

def verify (e : Term) (k : Key) (q : Probe) : Code (List Event) :=
  (eval "" e).bind fun r =>
    match r.value with
    | .object i => (probe i k q).bind fun d => .done [.verified q i k d]
    | _ => .blocked "descriptor target"

def command : Command → Code (List Event)
  | .declare x e => (eval x e).bind fun r => save true x r.value
  | .assign x e => (eval x e).bind fun r => save false x r.value
  | .define x star b => define x star b
  | .replaceProto x d => replace x d
  | .invoke e => (eval "" e).bind fun _ => .done []
  | .same a b =>
    (eval "" a).bind fun r => (eval "" b).bind fun u =>
      insist (Properties.same r.value u.value) (.done [.same r.value u.value])
  | .truth e =>
    (eval "" e).bind fun r => insist (Properties.same r.value (flag true)) (.done [.truth r.value])
  | .throws q => (trial q).bind fun r => .done [.thrown r.reason]
  | .verify e k q => verify e k q

theorem save_eq (declare : Bool) (x : String) (v : V) (s : World) :
    effect (save declare x v) s =
      ((if declare then s.bind x v else s.assign x v) >>= fun t => some ([],t)) := by
  rw [save,effect]
  cases (if declare then s.bind x v else s.assign x v) <;> rfl

theorem define_eq (x : String) (star : Bool) (b : Body) (s : World) :
    effect (define x star b) s = (s.define x star b >>= fun t => some ([],t)) := by
  rw [define,Flow.Linear.sequence,World.define]
  have created :
      effect (if star then generator x {body := b} else ordinary x) s =
        some (if star then s.generator x {body := b} else s.ordinary x) := by
    cases star <;> rfl
  rw [created]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [save_eq]
  rfl

theorem replace_eq (x : String) (d : Datum) (s : World) :
    effect (replace x d) s = (s.replace x d >>= fun t => some ([],t)) := by
  rw [replace,atObject,effect,World.replace]
  rcases s.read x with _|v
  · rfl
  cases v with
  | object i =>
    dsimp only [effect,fetch,Option.bind_eq_bind,Option.bind]
    cases s.change i d <;> rfl
  | _ => rfl

theorem verify_eq (e : Term) (k : Key) (q : Probe) (s : World) :
    effect (verify e k q) s = GeneratorMeta.step s (.verify e k q) := by
  rw [verify,Flow.Linear.sequence,eval_eq,GeneratorMeta.step,World.verify]
  rcases e.eval s "" with _|⟨⟨v,recv⟩,t⟩
  · rfl
  cases v with
  | object i =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.sequence,probe_eq]
    cases q.run t i k <;> rfl
  | _ => rfl

theorem command_eq (c : Command) (s : World) : effect (command c) s = GeneratorMeta.step s c := by
  cases c with
  | declare x e | assign x e =>
    rw [command,Flow.Linear.sequence,eval_eq,GeneratorMeta.step]
    rcases e.eval s x with _|⟨r,t⟩
    · rfl
    · dsimp only [Option.bind_eq_bind,Option.bind]
      rw [save_eq]; rfl
  | invoke e =>
    rw [command,Flow.Linear.sequence,eval_eq,GeneratorMeta.step]
    cases e.eval s "" <;> rfl
  | same a b =>
    rw [command,Flow.Linear.sequence,eval_eq,GeneratorMeta.step]
    rcases a.eval s "" with _|⟨x,t⟩
    · rfl
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.sequence,eval_eq]
    rcases b.eval t "" with _|⟨y,u⟩
    · rfl
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases Properties.same x.value y.value <;> rfl
  | truth e =>
    rw [command,Flow.Linear.sequence,eval_eq,GeneratorMeta.step]
    rcases e.eval s "" with _|⟨x,t⟩
    · rfl
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases Properties.same x.value (flag true) <;> rfl
  | throws q =>
    rw [command,Flow.Linear.sequence,trial_eq,GeneratorMeta.step]
    cases q.run s <;> rfl
  | define => exact define_eq ..
  | replaceProto => exact replace_eq ..
  | verify => exact verify_eq ..

theorem command_iff {c : Command} {s t : World} {events : List Event} :
    Runs machine (command c) s events t ↔ GeneratorMeta.Step s c (events,t) := by
  rw [Flow.Linear.runs_iff,command_eq,GeneratorMeta.step_iff]

end JsProof.Test262.GeneratorMetaComposition

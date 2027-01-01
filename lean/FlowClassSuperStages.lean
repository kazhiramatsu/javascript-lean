import FlowClassLinearScope
import SuperCall

/-! Compile every stage of super(...). The arguments and Construct may
    themselves run arbitrary linear subprograms on the same store.
    The caller supplies a scratch space restored by those subprograms. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Constructor
open SuperCall (Ops Exit Stage)
open Linear (Cell Code emit effect machine runs_iff sequence)

variable {S X E C A V : Type}

abbrev Command (S X E A : Type) := Code (S × X) (Except E A)
abbrev Program (S X E V : Type) := Code (S × X) (Exit E V)

def keep (x : X) (result : A × S) := (result.1,result.2,x)

def Models (code : Command S X E A) (run : S → SuperCall.Reply S E A) :=
  ∀ s x, effect code (s,x) = some (keep x (run s))

def stage (stage : Stage) (code : Command S X E A)
    (next : A → Program S X E V) : Program S X E V :=
  code.bind fun
    | .error e => .done (.stopped stage e)
    | .ok a => next a

def primitive (run : S → SuperCall.Reply S E A) : Command S X E A :=
  Cell.left.embed (emit run)

theorem primitive_models (run : S → SuperCall.Reply S E A) :
    Models (X := X) (primitive run) run := by
  intro s x
  rw [primitive,Cell.embedded,Linear.emit_effect]
  rfl

def finish (ops : Ops S E C A V) (v : V) : Program S X E V :=
  stage .bindThis (primitive (fun s => ops.bindThis s v)) fun _ =>
    (primitive (fun s => ops.elements s v)).bind fun
      | .error e => .done (.initializer v e)
      | .ok () => .done (.normal v)

def afterArguments (ops : Ops S E C A V)
    (construct : C → A → C → Command S X E V) (target fn : C) (args : A) :
    Program S X E V :=
  if ops.constructor fn then
    stage .construct (construct fn args target) (finish ops)
  else .done (.stopped .invalid ops.typeError)

def call (ops : Ops S E C A V) (arguments : Command S X E A)
    (construct : C → A → C → Command S X E V) (target : C) : Program S X E V :=
  stage .lookup (primitive ops.lookup) fun fn =>
    stage .arguments arguments (afterArguments ops construct target fn)

theorem stage_effect {code : Command S X E A} {run : S → SuperCall.Reply S E A}
    (ok : Models code run) (phase : Stage) (next : A → Program S X E V) (s x) :
    effect (stage phase code next) (s,x) =
      match run s with
      | (.error e,t) => some (.stopped phase e,t,x)
      | (.ok a,t) => effect (next a) (t,x) := by
  rw [stage,sequence,ok]
  rcases run s with ⟨_|_,_⟩ <;> rfl

theorem finish_effect (ops : Ops S E C A V) (v : V) (s : S) (x : X) :
    effect (finish ops v) (s,x) =
      match ops.bindThis s v with
      | (.error e,t) => some (.stopped .bindThis e,t,x)
      | (.ok (),t) =>
        match ops.elements t v with
        | (.error e,u) => some (.initializer v e,u,x)
        | (.ok (),u) => some (.normal v,u,x) := by
  rw [finish,stage_effect (primitive_models _)]
  rcases ops.bindThis s v with ⟨err|⟨⟩,t⟩
  · rfl
  dsimp only
  rw [sequence,primitive_models]
  rcases ops.elements t v with ⟨_|⟨⟩,_⟩ <;> rfl

end JsProof.Flow.Constructor

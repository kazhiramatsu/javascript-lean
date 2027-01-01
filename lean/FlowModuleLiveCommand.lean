import FlowModuleLiveExpression

/-!
Statement execution. An expression that throws aborts a normal
statement. Only the throws assertion consumes a matching exception.
Observe evaluates both operands in sequence and keeps their updates.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleLiveComposition
open ModuleLive (Location Slot Env V slot put UnitSource Graph Cmd)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

def perform (db : Modules.Table) (owner : String) : ModuleLive.Operation → Code Reply
  | .read rhs => expression db owner rhs
  | .assign x value => assign ⟨owner,x⟩ (.scalar value)

def discard (body : Code Reply) : Code Unit :=
  body.bind fun
    | .value _ => .done ()
    | .raised _ => .blocked "unexpected exception"

def update (db : Modules.Table) (owner x : String) (rhs : ModuleLive.Expr) : Code Unit :=
  (expression db owner rhs).bind fun
    | .value v => discard (assign ⟨owner,x⟩ v)
    | .raised _ => .blocked "assignment operand"

def increment (loc : Location) : Code Unit :=
  (read loc).bind fun
    | .value (.scalar (.number n)) =>
      fetch (ModuleLive.successor n) fun next => discard (assign loc next)
    | _ => .blocked "numeric binding expected"

def command (db : Modules.Table) (owner : String) : Cmd → Code Unit
  | .declaration x (.variable (some rhs))
  | .assign x rhs => update db owner x rhs
  | .declaration x (.lexical _ rhs) =>
    (expression db owner rhs).bind fun
      | .value v => initializeSlot ⟨owner,x⟩ v
      | .raised _ => .blocked "lexical initializer"
  | .declaration x (.definition label kind false) =>
    let loc : Location := ⟨owner,x⟩
    initializeSlot loc (.callable loc label kind)
  | .increment x => increment ⟨owner,x⟩
  | .observe equal left right =>
    (expression db owner left).bind fun
      | .raised _ => .blocked "left operand"
      | .value l =>
        (expression db owner right).bind fun
          | .raised _ => .blocked "right operand"
          | .value r => insist (l.same r == equal) (.done ())
  | .throws expected op =>
    (perform db owner op).bind fun
      | .raised err => insist (err == expected) (.done ())
      | .value _ => .blocked "missing exception"
  | .empty | .declaration _ (.variable none) | .declaration _ (.definition _ _ true)
  | .request .. | .publish .. | .forward .. | .star _ => .done ()

theorem perform_eq (db : Modules.Table) (owner : String) (op : ModuleLive.Operation) (s : Env) :
    effect (perform db owner op) s = ModuleLive.perform db owner s op := by
  cases op with
  | read => exact expression_eq _ _ _ _
  | assign => exact assign_eq _ _ _

theorem discard_eq (body : Code Reply) (s : Env) :
    effect (discard body) s = (ModuleLive.normal (effect body s)).map (Prod.mk ()) := by
  rw [discard,Flow.Linear.sequence]
  rcases effect body s with _|⟨_|_,_⟩ <;> rfl

theorem update_eq (db : Modules.Table) (owner x : String) (rhs : ModuleLive.Expr) (s : Env) :
    effect (update db owner x rhs) s =
      (ModuleLive.assign db owner s x rhs).map (Prod.mk ()) := by
  rw [update,Flow.Linear.sequence,expression_eq,ModuleLive.assign]
  rcases ModuleLive.eval db owner s rhs with _|⟨⟨v⟩|⟨_⟩,t⟩
  · rfl
  · change effect (discard (assign ⟨owner,x⟩ v)) t = _
    rw [discard_eq,assign_eq]
    rfl
  · rfl

theorem increment_eq (db : Modules.Table) (owner x : String) (s : Env) :
    effect (increment ⟨owner,x⟩) s =
      (ModuleLive.step db owner s (.increment x)).map (Prod.mk ()) := by
  rw [increment,Flow.Linear.sequence,read_eq,ModuleLive.step]
  dsimp only
  rcases ModuleLive.get s ⟨owner,x⟩ with _|⟨v⟩|⟨_⟩
  · rfl
  · cases v with
    | scalar d =>
      cases d with
      | number n =>
        dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
        cases ModuleLive.successor n with
        | none => rfl
        | some next =>
          change effect (discard (assign ⟨owner,x⟩ next)) s = _
          rw [discard_eq,assign_eq]
          rfl
      | _ => rfl
    | _ => rfl
  · rfl

theorem command_eq (db : Modules.Table) (owner : String) (cmd : Cmd) (s : Env) :
    effect (command db owner cmd) s = (ModuleLive.step db owner s cmd).map (Prod.mk ()) := by
  cases cmd with
  | declaration x decl =>
    cases decl with
    | «variable» rhs =>
      cases rhs with
      | some e => exact update_eq db owner x e s
      | none => rfl
    | lexical imm rhs =>
      rw [command,Flow.Linear.sequence,expression_eq,ModuleLive.step]
      rcases ModuleLive.eval db owner s rhs with _|⟨⟨v⟩|⟨_⟩,t⟩
      · rfl
      · exact initialize_eq ⟨owner,x⟩ v t
      · rfl
    | definition label kind hoisted =>
      cases hoisted with
      | true => rfl
      | false => exact initialize_eq _ _ _
  | assign x rhs => exact update_eq db owner x rhs s
  | increment => exact increment_eq _ _ _ _
  | observe expected left right =>
    rw [command,Flow.Linear.sequence,expression_eq,ModuleLive.step]
    rcases ModuleLive.eval db owner s left with _|⟨⟨l⟩|⟨_⟩,middle⟩
    · rfl
    · dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.sequence,expression_eq]
      rcases ModuleLive.eval db owner middle right with _|⟨⟨r⟩|⟨_⟩,t⟩
      · rfl
      · dsimp only [Option.bind_eq_bind,Option.bind]
        cases l.same r == expected <;> rfl
      · rfl
    · rfl
  | throws expected op =>
    rw [command,Flow.Linear.sequence,perform_eq,ModuleLive.step]
    rcases ModuleLive.perform db owner s op with _|⟨⟨_⟩|⟨err⟩,t⟩
    · rfl
    · rfl
    · dsimp only [Option.bind_eq_bind,Option.bind]
      cases err == expected <;> rfl
  | _ => rfl

end JsProof.Test262.ModuleLiveComposition

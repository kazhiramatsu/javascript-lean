import FlowTlaControl

/-! The missing-property pattern allocates its empty object before
evaluating the default. A class heritage expression executes under
the uninitialized inner name, which is released on both outcomes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaComposition
open ModuleAwait (Clock World Program Decl Expr Operand Iteration LoopHead V Outcome normal)
open Flow.Linear (Code effect store expansion machine fetch insist lookup sequence test
  store_read store_write store_test store_bind store_then store_fetch)

def bindName (init : Bool) (name : String) (value : V) : Action :=
  (change fun s => s.bind init name value).bind fun _ => .done normal

def initializeSlot (kind : ModuleAwait.Decl) (name : String) : ModuleAwait.Init → Action
  | .absent =>
    if kind == .variable || kind == .factory then .done normal
    else bindName (kind != .variable) name ModuleAwait.undef
  | .direct e => proceed (evaluate e) (bindName (kind != .variable) name)
  | .missingProperty e => .read fun w => .write (w.ref (.fresh .plain)).2
      (proceed (evaluate e) (bindName (kind != .variable) name))

theorem bind_eq (init : Bool) (name : String) (v : V) (w : World) :
    effect (bindName init name v) w =
      (do let t ← w.bind init name v; return (normal,t)) := by
  rw [bindName,Flow.Linear.resume,change,Flow.Linear.update_eq]
  rfl

theorem initialize_eq (kind : ModuleAwait.Decl) (name : String) (value : ModuleAwait.Init)
    (w : World) : effect (initializeSlot kind name value) w =
      ModuleAwait.initializeBinding w kind name value := by
  cases value with
  | absent =>
    rw [initializeSlot,ModuleAwait.initializeBinding]
    dsimp only
    cases kind == .variable || kind == .factory with
    | true => rfl
    | false => exact bind_eq _ _ _ _
  | direct e =>
    rw [initializeSlot,proceed,sequence,evaluate_eq,ModuleAwait.initializeBinding]
    dsimp only
    rcases ModuleAwait.evaluate w e with _|⟨⟨v⟩|⟨_⟩,t⟩
    · rfl
    · exact bind_eq _ _ _ _
    · rfl
  | missingProperty e =>
    rw [initializeSlot,effect,effect,proceed,sequence,evaluate_eq,ModuleAwait.initializeBinding]
    dsimp only
    rcases ModuleAwait.evaluate (w.ref (.fresh .plain)).2 e with _|⟨⟨v⟩|⟨_⟩,t⟩
    · rfl
    · exact bind_eq _ _ _ _
    · rfl

def allocate (entry : ModuleAwait.Entity) : Task Nat :=
  .read fun w =>
    let (id,t) := w.allocate entry
    .write t (.done id)

def heritage (fn : V) : Task V :=
  .read fun w => match w.atRef fn with
  | some .factory =>
    (allocate (.prototype none)).bind fun a =>
      (allocate (.base a)).bind fun b =>
        (allocate (.prototype (some a))).bind fun p =>
          (allocate (.derived b p)).bind fun id => .done (.object id)
  | _ => .blocked "no class factory"

theorem heritage_eq (fn : V) (w : World) :
    effect (heritage fn) w = ModuleAwait.heritage w fn := by
  rw [heritage,effect,ModuleAwait.heritage]
  cases w.atRef fn with
  | none => rfl
  | some a => cases a <;> rfl

def derive (x f : String) (e : ModuleAwait.Expr) : Action :=
  let localName := if x == "*default*" then none else some x
  .read fun w => .write (if x == "*default*" then w else w.enter x none) <|
    .read fun s => fetch (ModuleAwait.lookup f s.env) fun fn =>
      proceed (leave localName (evaluate e)) fun _ =>
        (heritage fn).bind (bindName true x)

private theorem install_eq (w : World) (fn : V) (name : String) :
    effect ((heritage fn).bind (bindName true name)) w =
      (do let (ctor,t) ← ModuleAwait.heritage w fn
          return (normal,← t.bind true name ctor)) := by
  rw [sequence,heritage_eq]
  cases ModuleAwait.heritage w fn with
  | none => rfl
  | some p => exact bind_eq _ _ _ _

theorem derive_eq (x f : String) (e : ModuleAwait.Expr) (w : World) :
    effect (derive x f e) w = ModuleAwait.derive w x f e := by
  rw [derive,ModuleAwait.derive]
  dsimp only
  rw [effect,effect,effect,Flow.Linear.lookup]
  generalize (if x == "*default*" then w else w.enter x none) = s
  cases ModuleAwait.lookup f s.env with
  | none => rfl
  | some fn =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [proceed,sequence,(Models.leave (f := fun t => ModuleAwait.evaluate t e)
      (fun t => evaluate_eq t e) _)]
    dsimp only [ModuleAwait.scopeExit,Option.bind_eq_bind,Option.bind]
    cases ModuleAwait.evaluate s e with
    | none => rfl
    | some p =>
      obtain ⟨out,t⟩ := p
      dsimp only
      cases x == "*default*" with
      | true =>
        cases out with
        | rejected => rfl
        | fulfilled => exact install_eq _ _ _
      | false =>
        cases t.exit with
        | none => rfl
        | some u =>
          cases out with
          | rejected => rfl
          | fulfilled => exact install_eq _ _ _

end JsProof.Test262.TlaComposition

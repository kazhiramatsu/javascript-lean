import FlowModuleThenStart

/-!
Each namespace read consults the current live bindings. Read the
requested export before inspecting its name or calling it. A failed
comparison is a normal Boolean result here. Its caller turns that value
into a rejected reaction and skips subsequent body actions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleThenComposition
open ModuleThen (State World View Request Reaction Engine Action)
open ModuleDynamic (returned assertionFailed)
open Async (Outcome)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

def record (v : View) (ok : Bool) : Code Bool :=
  .read fun s => .write {s with view := v} (.done ok)

def inspect (r : Request) : Action → Code Bool
  | .count => .read fun s => record {s.view with count := s.view.count + 1} true
  | .invoke key => .read fun s =>
    fetch (ModuleGlobal.step ModuleGlobal.standard r.db r.name s.view.world
      (.call (.direct .helper) key)) fun w => record {s.view with world := w} true
  | .write name value => .read fun s =>
    fetch (ModuleLive.normal (ModuleLive.setValue s.view.world.locals ⟨r.name,name⟩ (.scalar value)))
      fun locals => record {s.view with world := {s.view.world with locals}} true
  | .observe key op expected => .read fun s =>
    fetch (ModuleLive.member r.db s.view.world.locals key r.ns) fun
      | .value v => fetch (ModuleThen.use r s.view.world v op) fun (actual,w) =>
        record (ModuleThen.record s.view w) (actual.same (.scalar expected))
      | _ => .blocked "abrupt namespace lookup"

def process (r : Request) : List Action → Code Bool
  | [] => .done true
  | a :: rest => (inspect r a).bind fun ok => if ok then process r rest else .done false

def pack (s : State) (pair : View × Bool) := (pair.2,{s with view := pair.1})

theorem inspect_eq (r : Request) (a : Action) (s : State) :
    effect (inspect r a) s = (ModuleThen.inspect r s.view a).map (pack s) := by
  cases a with
  | count => rfl
  | invoke k =>
    rw [inspect,effect,ModuleThen.inspect,ModuleThen.effect] <;> try (intros; contradiction)
    cases ModuleGlobal.step ModuleGlobal.standard r.db r.name s.view.world
      (.call (.direct .helper) k) <;> rfl
  | write name value =>
    rw [inspect,effect,ModuleThen.inspect,ModuleThen.effect] <;> try (intros; contradiction)
    cases ModuleLive.normal (ModuleLive.setValue s.view.world.locals ⟨r.name,name⟩ (.scalar value))
      <;> rfl
  | observe k op expected =>
    rw [inspect,effect,ModuleThen.inspect,ModuleThen.query]
    cases ModuleLive.member r.db s.view.world.locals k r.ns with
    | none => rfl
    | some result =>
      cases result with
      | value v =>
        dsimp only [fetch,Option.bind_eq_bind,Option.bind]
        cases ModuleThen.use r s.view.world v op <;> rfl
      | _ => rfl

theorem process_eq (r : Request) (xs : List Action) (s : State) :
    effect (process r xs) s = (ModuleThen.process r xs s.view).map (pack s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
    rw [process,Flow.Linear.sequence,inspect_eq,ModuleThen.process]
    rcases ModuleThen.inspect r s.view a with _|⟨v,b⟩
    · rfl
    cases b with
    | false => rfl
    | true => exact ih {s with view := v}

variable {r : Request} {xs ys : List Action} {s t : State} {b : Bool}

theorem process_iff : Runs machine (process r xs) s b t ↔
    ModuleThen.Processes r xs s.view t.view b ∧ t = {s with view := t.view} := by
  rw [Flow.Linear.runs_iff,process_eq]
  constructor
  · intro ok
    rcases hit : ModuleThen.process r xs s.view with _|⟨v,flag⟩ <;> rw [hit] at ok
    · contradiction
    · cases ok; exact ⟨ModuleThen.processed hit,rfl⟩
  · rintro ⟨ran,frame⟩
    rw [ran.result]
    exact congrArg some (congrArg (Prod.mk b) frame.symm)

theorem append : Runs machine (process r (xs ++ ys)) s b t ↔
    (b = false ∧ Runs machine (process r xs) s false t) ∨
      ∃ mid, Runs machine (process r xs) s true mid ∧ Runs machine (process r ys) mid b t := by
  have compose : effect (process r (xs ++ ys)) s =
      effect ((process r xs).bind fun ok => if ok then process r ys else .done false) s := by
    induction xs generalizing s with
    | nil => rfl
    | cons a xs ih =>
      rw [Flow.Linear.sequence,List.cons_append,process,process,Flow.Linear.sequence,
        Flow.Linear.sequence]
      rcases effect (inspect r a) s with _|⟨flag,after⟩
      · rfl
      cases flag
      · rfl
      · have tail := @ih after
        rw [Flow.Linear.sequence] at tail
        exact tail
  rw [Flow.Linear.runs_iff,compose,← Flow.Linear.runs_iff,Runs.bind_iff]
  constructor
  · rintro ⟨flag,mid,pre,rest⟩
    cases flag
    · cases rest; exact .inl ⟨rfl,pre⟩
    · exact .inr ⟨_,pre,rest⟩
  · rintro (⟨rfl,pre⟩|⟨_,pre,rest⟩)
    · exact ⟨false,_,pre,.done⟩
    · exact ⟨true,_,pre,rest⟩

end JsProof.Test262.ModuleThenComposition

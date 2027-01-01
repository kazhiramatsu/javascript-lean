import FlowLinear
import Test262AsyncEvalParamsCall

/-! Parameter initialization and dynamic declaration instantiation. A
conflict fails before any declaration write. An async function settles
the already allocated capability and a generator throws before creating
an iterator. A non-conflicting declaration is also executable. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncEvalParamsComposition
open Flow.Linear (Code effect fetch)
open AsyncEvalParams (Global Store)
abbrev Fn := AsyncEvalParams.Function
abbrev Decl := AsyncEvalParams.Inner.Declaration
abbrev Output := AsyncEvalParams.Result
abbrev Source := AsyncEvalParams.Program

variable {A : Type}

def note (e : AsyncEvalParams.Event) (next : Code Store A) : Code Store A :=
  .read fun s => .write (s.note e) next

def enter (f : Fn) (d : Decl) (next : Code Store A) : Code Store A :=
  let start := note (.parameters f.position.origin) (note (.directEval d.name) next)
  if f.generator then start else note .capability start

theorem enter_eq (f : Fn) (d : Decl) (next : Code Store A) (old : Global) :
    effect (enter f d next) ⟨old,[],[]⟩ = effect next (f.begin old d.name) := by
  unfold enter AsyncEvalParams.Function.begin
  cases f.generator <;> rfl

def declare (d : Decl) (next : Code Store A) : Code Store A :=
  let save : Code Store A := .read fun s =>
    .write {s with locals := (d.name,d.initial) :: s.locals} next
  note (.introduced d.name) (match d.initial with
    | none => save
    | some v => note (.assigned d.name v) save)

theorem declare_eq (d : Decl) (next : Code Store A) (s : Store) :
    effect (declare d next) s = effect next (s.declare d) := by
  unfold declare AsyncEvalParams.Store.declare
  cases d.initial <;> rfl

def finish (generator failed : Bool) : Code Store AsyncEvalParams.Completion :=
  if failed then
    note .syntaxError
      (if generator then .done .thrown else note (.settle true) (.done (.promise true)))
  else if generator then note .createIterator (.done .suspended)
  else note .startBody (note (.settle false) (.done (.promise false)))

def pack (r : Output) := (r.completion,r.state)

theorem finish_eq (generator failed : Bool) (s : Store) :
    effect (finish generator failed) s =
      some (pack (if failed then AsyncEvalParams.failAt generator s
        else AsyncEvalParams.normalAt generator s)) := by
  cases generator <;> cases failed <;> rfl

def activate (f : Fn) (d : Decl) : Code Store AsyncEvalParams.Completion :=
  enter f d (.read fun _ =>
    match AsyncEvalParams.instantiate f d.name with
    | .syntaxError => finish f.generator true
    | .caller => declare d (finish f.generator false)
    | .isolated => .blocked "strict eval outside the profile")

theorem activate_eq (f : Fn) (d : Decl) (old : Global) :
    effect (activate f d) ⟨old,[],[]⟩ = (f.invoke old d).map pack := by
  rw [activate,enter_eq,effect,AsyncEvalParams.Function.invoke]
  dsimp only
  cases AsyncEvalParams.instantiate f d.name with
  | syntaxError => exact finish_eq _ true _
  | caller => rw [declare_eq]; exact finish_eq _ false _
  | isolated => rfl

def execute (f : Fn) : Code Store AsyncEvalParams.Completion :=
  fetch (AsyncEvalParams.Inner.parse f.text) (activate f)

theorem execute_eq (f : Fn) (old : Global) :
    effect (execute f) ⟨old,[],[]⟩ = (f.run old).map pack := by
  rw [execute,Flow.Linear.lookup,AsyncEvalParams.Function.run]
  cases AsyncEvalParams.Inner.parse f.text with
  | none => rfl
  | some d => exact activate_eq f d old

end JsProof.Test262.AsyncEvalParamsComposition

import FlowAsyncPromiseMethodReaction
import FlowSeries

/-! The Script runs synchronously before the FIFO starts. The getters
    installed here are consulted later by the same resolver program.
    A failed declaration or a missing binding has no successor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseMethodComposition
open Async (Outcome)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)

open PromiseMethod (Statement Then)

def publish (name : String) (method : Then) : Small Unit :=
  (evaluate {} .newObject).bind fun v =>
    .read fun t => .write (PromiseMethod.install t v method) <|
      update fun w => w.put name (.value v)

def replace (name : String) (method : Then) : Small Unit :=
  .read fun s =>
    match s.read name with
    | none => .blocked "missing thenable"
    | some v =>
      if PromiseMethod.allowed v then
        match s.getThen v with
        | .accessor _ => .blocked "cannot replace then accessor"
        | _ => .write (PromiseMethod.install s v method) (.done ())
      else .blocked "then target is a primitive"

def wrap (name : String) (x : PromiseMethod.Expr) : Small Unit :=
  .read fun s =>
    match s.read name with
    | some (.promise id) =>
      if s.original id then
        .write (PromiseMethod.install s (.promise id) (.callable (.wrapper x))) (.done ())
      else .blocked "then already changed"
    | _ => .blocked "missing native promise"

def statement : Statement → Small Unit
  | .reserve name => .read fun s =>
    if (PromiseMethod.lookup name s.globals).isNone then
      .write (s.bind name (.value Async.undef)) (.done ())
    else .blocked "duplicate binding"
  | .init name x => (evaluate {} x).bind fun v => update fun t => t.put name (.value v)
  | .array => .read fun s =>
    if s.array then .blocked "array already declared" else .write {s with array := true} (.done ())
  | .push x => update fun s => s.append {} x
  | .test op => update fun s => s.verify op
  | .accessor name x => replace name (.accessor x)
  | .thenable name code => publish name (.callable (.custom code))
  | .wrapper name x => wrap name x
  | .poison name x => publish name (.accessor x)
  | .overrideThen name code => replace name (.callable (.custom code))
  | .chain head links save => (start head).bind fun id =>
    (chain id links).bind fun result =>
      match save with
      | none => .done ()
      | some name => update fun s => s.put name (.value (.promise result))
  | .invoke name x => .read fun s =>
    match PromiseMethod.lookup name s.globals with
    | some (.resolver cap reject) => invoke cap reject x
    | _ => .blocked "expected resolver"

def scriptCode := Flow.Series.compile statement

theorem statement_exact (s : World) (st : Statement) :
    Changes (statement st) s (PromiseMethod.execute s st) := by
  cases st <;> rw [statement,PromiseMethod.execute]
  case reserve name =>
    apply Changes.read
    cases (PromiseMethod.lookup name s.globals).isNone
    · exact Changes.fail
    · exact Changes.write Changes.done
  case init =>
    apply Gives.thenDo (evaluate_exact _ _ _)
    exact fun _ _ => Changes.update _
  case array =>
    apply Changes.read
    cases s.array
    · exact Changes.write Changes.done
    · exact Changes.fail
  case push => exact Changes.update _
  case test => exact Changes.update _
  case wrapper name x =>
    apply Changes.read
    cases s.read name with
    | none => exact Changes.fail
    | some v =>
      cases v with
      | promise id =>
        dsimp only [Bind.bind,Option.bind]
        cases s.original id
        · exact Changes.fail
        · exact Changes.write Changes.done
      | _ => exact Changes.fail
  case chain head links save =>
    apply Gives.thenDo (start_exact _ _)
    intro id t
    apply Gives.thenDo (chain_exact _ _ _)
    intro result u
    cases save with
    | none => exact Changes.done
    | some => exact Changes.update _
  case invoke name x =>
    apply Changes.read
    cases PromiseMethod.lookup name s.globals with
    | none => exact Changes.fail
    | some binding => cases binding <;> first | exact Changes.fail | exact invoke_exact _ _ _ _
  all_goals
    first
    | unfold publish
      apply Gives.thenDo (evaluate_exact _ _ _)
      exact fun _ _ => Changes.read (Changes.write (Changes.update _))
    | rename_i name _
      apply Changes.read
      cases s.read name with
      | none => exact Changes.fail
      | some v =>
        dsimp only [Bind.bind,Option.bind]
        cases PromiseMethod.allowed v
        · exact Changes.fail
        · cases s.getThen v <;> first | exact Changes.fail | exact Changes.write Changes.done

theorem script_exact (s : World) (xs : List Statement) :
    Changes (scriptCode xs) s (PromiseMethod.scriptRun s xs) := by
  induction xs generalizing s with
  | nil => exact Changes.done
  | cons st xs ih =>
    rw [PromiseMethod.scriptRun]
    exact Changes.thenDo (statement_exact s st) ih

theorem script_append {xs ys : List Statement} {s t : World} :
    Runs smallVM (scriptCode (xs ++ ys)) s () t ↔
      ∃ u, Runs smallVM (scriptCode xs) s () u ∧ Runs smallVM (scriptCode ys) u () t :=
  Flow.Series.append

end JsProof.Test262.PromiseMethodComposition

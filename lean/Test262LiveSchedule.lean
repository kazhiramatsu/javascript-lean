import Test262LiveSyntax

/-!
The observable order of successful synchronous InnerModuleEvaluation.
Mark on entry and execute after dependencies. Re-entering an active
module via a cycle does not enqueue a second execution. No asynchronous
or failing module is assigned a successful trace by this projection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleLive

inductive Task where
  | visit (name : String)
  | finish (src : UnitSource)
  deriving Repr

abbrev Tasks := List Task

def find (name : String) : Graph → Option UnitSource
  | [] => none
  | u :: tail => if name = u.name then some u else find name tail

def expand (src : UnitSource) (rest : Tasks) : Tasks :=
  (Modules.requests (record src.code)).map Task.visit ++ .finish src :: rest

def schedule (graph : Graph) : Nat → List String → Tasks → Option Graph
  | 0, _, _ => none
  | _+1, _, [] => some []
  | fuel+1, seen, .visit name :: tail =>
    if seen.contains name then schedule graph fuel seen tail
    else match find name graph with
      | none => none
      | some src => schedule graph fuel (name :: seen) (expand src tail)
  | fuel+1, seen, .finish src :: tail =>
    match schedule graph fuel seen tail with
    | none => none
    | some rest => some (src :: rest)

def order (graph : Graph) (entry : String) : Option Graph :=
  schedule graph (Modules.loadBudget (database graph) + graph.length) [] [.visit entry]

inductive Orders (g : Graph) : List String → Tasks → Graph → Prop where
  | done : Orders g seen [] []
  | seen : visited.contains name = true → Orders g visited tail out →
      Orders g visited (.visit name :: tail) out
  | enter : visited.contains name = false → find name g = some src →
      Orders g (name :: visited) (expand src tail) out →
      Orders g visited (.visit name :: tail) out
  | finish : Orders g seen tail out → Orders g seen (.finish src :: tail) (src :: out)

theorem schedule_sound {g fuel seen tasks out} (ok : schedule g fuel seen tasks = some out) :
    Orders g seen tasks out := by
  induction fuel generalizing seen tasks out with
  | zero => cases ok
  | succ fuel ih =>
    cases tasks with
    | nil => cases ok; exact .done
    | cons task tail =>
      cases task with
      | visit name =>
        rw [schedule] at ok
        cases known : seen.contains name with
        | true =>
          rw [ite_eq_left known] at ok
          exact .seen known (ih ok)
        | false =>
          rw [ite_eq_right (by rw [known]; decide)] at ok
          cases found : find name g with
          | none => rw [found] at ok; cases ok
          | some u =>
            rw [found] at ok
            exact .enter known found (ih ok)
      | finish src =>
        rw [schedule] at ok
        cases rest : schedule g fuel seen tail with
        | none => rw [rest] at ok; cases ok
        | some us =>
          rw [rest] at ok
          cases ok
          exact .finish (ih rest)

theorem Orders.unique {g seen tasks a b} (left : Orders g seen tasks a)
    (right : Orders g seen tasks b) : a = b := by
  induction left generalizing b with
  | done => cases right; rfl
  | seen old _ ih =>
    cases right with
    | seen _ next => exact ih next
    | enter fresh _ _ => rw [old] at fresh; cases fresh
  | enter fresh hit _ ih =>
    cases right with
    | seen old _ => rw [old] at fresh; cases fresh
    | enter _ other next =>
      rw [hit] at other
      cases other
      exact ih next
  | finish _ ih =>
    cases right with
    | finish next => rw [ih next]

theorem Orders.stable {g visited tasks result} (h : Orders g visited tasks result) :
    ∃ k, ∀ n, k ≤ n → schedule g n visited tasks = some result := by
  induction h with
  | done =>
    refine ⟨1,?_⟩
    rintro (_ | n) bound
    · cases bound
    · rfl
  | seen old _ ih =>
    obtain ⟨k,ok⟩ := ih
    refine ⟨k+1,?_⟩
    rintro (_ | n) bound
    · cases bound
    rw [schedule,ite_eq_left old]
    exact ok n (Nat.le_of_succ_le_succ bound)
  | enter fresh found _ ih =>
    obtain ⟨k,ok⟩ := ih
    refine ⟨k+1,?_⟩
    rintro (_ | n) bound
    · cases bound
    rw [schedule,ite_eq_right (by rw [fresh]; decide),found]
    exact ok n (Nat.le_of_succ_le_succ bound)
  | finish _ ih =>
    obtain ⟨k,ok⟩ := ih
    refine ⟨k+1,?_⟩
    rintro (_ | n) bound
    · cases bound
    rw [schedule,ok n (Nat.le_of_succ_le_succ bound)]

end JsProof.Test262.ModuleLive

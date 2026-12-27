import Test262ModuleJSONEffects

/-!
Each dependency and assertion consumes the previous heap. A wrong
expectation can yield false only when the entire prefix succeeded
and the current command is itself an observation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJSON
open Values

open Objects

def advance (c : Scope) (s : World) (a : Action) : Option World := do
  let (true,t) ← action c s a | none
  return t

def execute (c : Scope) (s : World) (body : List Action) :=
  body.foldlM (advance c) s

inductive Runs (c : Scope) : World → List Action → World → Prop where
  | nil : Runs c s [] s
  | cons : action c s a = some (true,t) → Runs c t steps final → Runs c s (a::steps) final

theorem run_iff {c s body t} :
    execute c s body = some t ↔ Runs c s body t := by
  unfold execute
  induction body generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons a xs ih =>
    rw [List.foldlM_cons]
    constructor
    · intro h
      obtain ⟨m,first,rest⟩ := Assign.bind_some_iff.mp h
      unfold advance at first
      obtain ⟨⟨result,v⟩,hit,first⟩ := Assign.bind_some_iff.mp first
      cases result with
      | false => contradiction
      | true =>
        cases first
        exact .cons hit (ih.mp rest)
    · intro h; cases h with
      | cons hit rest =>
        exact Assign.bind_some_iff.mpr ⟨_,by rw [advance,hit]; rfl,ih.mpr rest⟩

def start (g : Graph) : World := {heap := g.loaded.heap}

def dependency (g : Graph) (s : World) (p : Program) :=
  execute ⟨g,p,none⟩ s p.steps

def before (g : Graph) :=
  g.loaded.deps.foldlM (dependency g) (start g)

inductive Imports (g : Graph) : World → List Program → World → Prop where
  | nil : Imports g s [] s
  | cons : Runs ⟨g,p,none⟩ s p.steps t → Imports g t ps out → Imports g s (p::ps) out

theorem imports_iff {g s out} {ps : List Program} :
    ps.foldlM (dependency g) s = some out ↔ Imports g s ps out := by
  induction ps generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons p ps ih =>
    rw [List.foldlM_cons]
    constructor
    · intro h
      obtain ⟨m,a,b⟩ := Assign.bind_some_iff.mp h
      exact .cons (run_iff.mp a) (ih.mp b)
    · intro h; cases h with
      | cons a b => exact Assign.bind_some_iff.mpr ⟨_,run_iff.mpr a,ih.mpr b⟩

-- The last check is the only one allowed to fail in a control.
def finalStep (c : Scope) (s : World) (a : Action) : Option (Bool × World) := do
  guard a.observation
  action c s a

def synchronous (c : Scope) (s : World) (body : List Action) : Option (Bool × World) := do
  let a::xs := body.reverse | none
  let t ← execute c s xs.reverse
  finalStep c t a

theorem observed {c s body b t} (ok : synchronous c s body = some (b,t)) :
    ∃ init a m, body = init ++ [a] ∧ Runs c s init m ∧ a.observation = true ∧
      action c m a = some (b,t) := by
  unfold synchronous at ok
  cases rev : body.reverse with
  | nil => rw [rev] at ok; contradiction
  | cons a xs =>
    rw [rev] at ok
    obtain ⟨m,prior,ok⟩ := Assign.bind_some_iff.mp ok
    unfold finalStep at ok
    obtain ⟨_,check_,ok⟩ := Assign.bind_some_iff.mp ok
    have eq := congrArg List.reverse rev
    rw [List.reverse_reverse,List.reverse_cons] at eq
    exact ⟨xs.reverse,a,m,eq,run_iff.mp prior,acceptedGuard check_,ok⟩

end JsProof.Test262.ModuleJSON

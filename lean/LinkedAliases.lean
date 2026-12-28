import Certificate

/-!
Straight-line immutable references to one imported callback. The
source checker tracks initialized names. The semantic environment
stores values, including an arbitrary untouched outer environment.
-/

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace JsProof.Linked

structure Alias where
  name : String
  offset : Nat
  init : String
  valueOffset : Nat
  deriving Lean.ToExpr, Repr

namespace Alias

def initialized (names : List String) (key : String) :=
  names.any (fun x => decide (x = key))

private theorem present {names : List String} {key : String}
    (h : initialized names key = true) : key ∈ names := by
  unfold initialized at h
  induction names with
  | nil => cases h
  | cons x xs ih =>
    rw [List.any_cons,Bool.or_eq_true] at h
    rcases h with hit | tail
    · cases (of_decide_eq_true hit : x = key)
      exact .head _
    · exact .tail _ (ih tail)

/-- A source must already be initialized. New names are unique and
cannot shadow the import. The reader also excludes the formal and the
declaration name, even when the alias is never used. -/
def available (names : List String) : List Alias → String → Bool
  | [],last => initialized names last
  | a::as,last => (!initialized names a.name && initialized names a.init) &&
      available (a.name::names) as last

/-- Read each initializer in the environment that exists at that point.
No substitution across a TDZ or an arbitrary expression is permitted. -/
def evaluate {α : Type} (env : List (String × α)) : List Alias → String → Option α
  | [],last => env.lookup last
  | a::as,last => do
    let value ← env.lookup a.init
    evaluate ((a.name,value)::env) as last

variable {α : Type} {v : α} {env : List (String × α)} {names : List String}
  {steps : List Alias} {last : String}

theorem evaluate_eq (ready : available names steps last = true)
    (holds : ∀ key ∈ names, env.lookup key = some v) :
    evaluate env steps last = some v := by
  induction steps generalizing names env with
  | nil => exact holds last (present ready)
  | cons a as ih =>
    rw [available,Bool.and_eq_true,Bool.and_eq_true] at ready
    have bound := holds a.init (present ready.1.2)
    rw [evaluate,bound]
    apply ih ready.2
    intro key h
    rw [List.lookup]
    rcases List.mem_cons.mp h with eq | mem
    · subst key
      rw [show (a.name == a.name) = true from decide_eq_true rfl]
    · split
      · rfl
      · exact holds key mem

/-- The import can denote any value, including a function object.
The final reference has exactly its identity. -/
theorem preserves {source : String} (ready : available [source] steps last = true)
    (value : α) (rest : List (String × α)) :
    evaluate ((source,value)::rest) steps last = some value := by
  apply evaluate_eq ready
  intro key h
  rw [List.mem_singleton.mp h,List.lookup]
  rw [show (source == source) = true from decide_eq_true rfl]

end Alias

end JsProof.Linked

import Test262StringCallbackBody

/-! Hoist every declared ordinary function before evaluating the
expressions. An assertion catches abrupt completion and continues
from the same heap. Reusing a name resolves to the same function. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCallback
open Objects
open Values (Text)
open StringScripts (World)
open Strings.Replacement (Mode)

structure Action where
  name : String
  mode : Mode
  subject : Text
  search : Text
  expected : Expected
  deriving Repr, Lean.ToExpr

abbrev Definitions := List (String × Behavior)
abbrev Environment := List (String × ObjectId × Behavior)

structure Program where
  functions : Definitions
  actions : List Action
  deriving Repr, Lean.ToExpr

def declare : Definitions → World → Environment × World
  | [],h => ([],h)
  | (name,behavior) :: rest,h =>
    let (id,t) := h.allocate {}
    let (env,u) := declare rest t
    ((name,id,behavior) :: env,u)

inductive Declared : Definitions → World → Environment → World → Prop where
  | empty : Declared [] h [] h
  | allocate : h.allocate {} = (fn,t) → h.node fn = none → t.node fn = some {} →
      Declared rest t env u →
      Declared ((name,b) :: rest) h ((name,fn,b) :: env) u

theorem declared (eq : declare defs h = (env,t)) : Declared defs h env t := by
  induction defs generalizing h env with
  | nil => cases eq; exact .empty
  | cons binding rest ih =>
    obtain ⟨name,b⟩ := binding
    rw [declare] at eq
    cases hit : declare rest (h.allocate {}).2 with
    | mk tail u =>
      dsimp only at eq
      rw [hit] at eq
      cases eq
      exact .allocate rfl (h.allocate_fresh {}) (h.node_allocate {}) (ih hit)

def resolve (env : Environment) (name : String) :=
  (env.find? (fun p => p.1 == name)).map Prod.snd

def step (env : Environment) (a : Action) (h : World) : Option World := do
  let (fn,b) ← resolve env a.name
  let out ← run fn b.call a.mode a.subject a.search h
  if observe out a.expected then return out.heap else none

def Step (env : Environment) (a : Action) (h t : World) :=
  ∃ fn b out, resolve env a.name = some (fn,b) ∧
    Evaluated fn b.call a.mode a.subject a.search h out ∧
    Observed out a.expected ∧ t = out.heap

theorem stepped (ok : step env a h = some t) : Step env a h t := by
  obtain ⟨⟨fn,b⟩,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨out,ran,finish⟩ := Assign.bind_some_iff.mp rest
  split at finish
  next checked => cases finish; exact ⟨fn,b,out,found,evaluated ran,observed checked,rfl⟩
  next => cases finish

def sequence (env : Environment) : List Action → World → Option World
  | [],h => some h
  | a :: rest,h => do sequence env rest (← step env a h)

inductive Sequence (env : Environment) : List Action → World → World → Prop
  | done : Sequence env [] h h
  | next : Step env a h t → Sequence env rest t u → Sequence env (a :: rest) h u

theorem sequenced (ok : sequence env actions h = some u) : Sequence env actions h u := by
  induction actions generalizing h with
  | nil => cases ok;exact .done
  | cons _ _ ih =>
    obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped first) (ih rest)

def check (p : Program) :=
  let (env,h) := declare p.functions StringScripts.initial
  !p.actions.isEmpty && (sequence env p.actions h).isSome

def Verified (p : Program) :=
  p.actions.isEmpty = false ∧
  ∃ env h t, Declared p.functions StringScripts.initial env h ∧ Sequence env p.actions h t

theorem verified (ok : check p = true) : Verified p := by
  rw [check] at ok
  cases eq : declare p.functions StringScripts.initial with
  | mk env h =>
    rw [eq] at ok
    dsimp only at ok
    obtain ⟨nonempty,success⟩ := (Bool.and_eq_true ..).mp ok
    cases ran : sequence env p.actions h with
    | none => rw [ran] at success; cases success
    | some t => exact ⟨Bool.not_eq_true' _ |>.mp nonempty,env,h,t,declared eq,sequenced ran⟩

end JsProof.Test262.StringCallback

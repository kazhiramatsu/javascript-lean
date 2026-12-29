import Test262IteratorBindingCalls

/-! Each iteration closes over the selected factory only. Every
expression in that body starts with the heap and symbol pool left
by the previous expression. No bound object escapes the block. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorBinding
open Objects
open IteratorInputs (State)
open IteratorPlan (Apply)
open IteratorTrace (Memory)

def execute (s : State) (a : Apply) : Mode → Test → Option State
  | .direct,.direct self arg want => direct s a self arg want
  | .bindReceiver,.factory value exp => factory s a false value exp
  | .bindNext,.factory value exp => factory s a true value exp
  | _,_ => none

inductive Executed (s : State) (a : Apply) : Mode → Test → State → Prop
  | direct : Direct s a self arg want t → Executed s a .direct (.direct self arg want) t
  | receiver : Factory s a false v exp t → Executed s a .bindReceiver (.factory v exp) t
  | next : Factory s a true v exp t → Executed s a .bindNext (.factory v exp) t

theorem executed {s a mode q t} (ok : execute s a mode q = some t) : Executed s a mode q t := by
  cases mode <;> cases q
  · exact .direct (directed ok)
  · cases ok
  · cases ok
  · exact .receiver (via_factory ok)
  · cases ok
  · exact .next (via_factory ok)

def run (s : State) (a : Apply) (mode : Mode) : List Test → Option State
  | [] => some s
  | q::qs => do run (← execute s a mode q) a mode qs

inductive Steps (a : Apply) (mode : Mode) : State → List Test → State → Prop where
  | nil : Steps a mode s [] s
  | cons : Executed s a mode q t → Steps a mode t qs u → Steps a mode s (q::qs) u

theorem steps {s a mode qs t} (ok : run s a mode qs = some t) : Steps a mode s qs t := by
  induction qs generalizing s with
  | nil => cases ok; exact .nil
  | cons q qs ih =>
    obtain ⟨t,ran,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (executed ran) (ih rest)

structure Program where
  mode : Mode
  actions : List Apply
  tests : List Test
  deriving Repr, Lean.ToExpr

def loop (p : Program) (h : Memory) : List Apply → Bool
  | [] => true
  | a :: rest => (run ⟨h,none,[]⟩ a p.mode p.tests).isSome && loop p h rest

inductive Loop (p : Program) (h : Memory) : List Apply → Prop where
  | nil : Loop p h []
  | cons : Steps a p.mode ⟨h,none,[]⟩ p.tests t → Loop p h rest → Loop p h (a::rest)

theorem looped {p h actions} (ok : loop p h actions = true) : Loop p h actions := by
  induction actions with
  | nil => exact .nil
  | cons a rest ih =>
    obtain ⟨accepted,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases got : run ⟨h,none,[]⟩ a p.mode p.tests with
    | none => rw [got] at accepted; cases accepted
    | some t => exact .cons (steps got) (ih tail)

def check (p : Program) := (IteratorLazy.methods home p.actions).any fun h => loop p h p.actions

def Verified (p : Program) :=
  ∃ h, IteratorLazy.Methods home p.actions h ∧ Loop p h p.actions

theorem verified {p} (ok : check p = true) : Verified p := by
  cases e : IteratorLazy.methods home p.actions with
  | none => rw [check,e] at ok; cases ok
  | some h =>
    rw [check,e] at ok
    exact ⟨h,IteratorLazy.prepared e,looped ok⟩

end JsProof.Test262.IteratorBinding

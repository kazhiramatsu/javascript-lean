import Test262StringEntranceRun

/-! Each caught exception leaves the next assertion in the terminal
heap of the preceding invocation. An optional declaration is evaluated
exactly once outside the assertion callbacks. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringEntrance
open StringScripts (World Argument)

abbrev Binding := Option (String × Argument)

structure Program where
  binding : Binding
  method : Method
  first : Action
  rest : List Action
  deriving Lean.ToExpr, Repr

def prepare (m : Method) (binding : Binding) :=
  let h := (StringGuard.initial m.target).heap
  match binding with
  | none => some h
  | some (name,x) => StringScripts.define name true x h

def run (m : Method) (h : World) : List Action → Option World
  | [] => some h
  | a :: xs => do
    let t ← step h m a
    run m t xs

inductive Steps (m : Method) : World → List Action → World → Prop where
  | done : Steps m h [] h
  | next : Step h m a t → Steps m t rest u → Steps m h (a :: rest) u

theorem runs (ok : run m h xs = some u) : Steps m h xs u := by
  induction xs generalizing h with
  | nil => cases ok;exact .done
  | cons _ _ ih =>
    obtain ⟨t,first,tail⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .next (stepped first) (ih tail)

def check (p : Program) :=
  ((prepare p.method p.binding).bind (fun h => run p.method h (p.first :: p.rest))).isSome

def Verified (p : Program) :=
  ∃ h u, prepare p.method p.binding = some h ∧ Steps p.method h (p.first :: p.rest) u

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : prepare p.method p.binding with
  | none => rw [hit] at ok;cases ok
  | some h =>
    rw [hit] at ok
    change (run p.method h (p.first :: p.rest)).isSome = true at ok
    cases done : run p.method h (p.first :: p.rest) with
    | none => rw [done] at ok;cases ok
    | some u => exact ⟨h,u,hit,runs done⟩

end JsProof.Test262.StringEntrance

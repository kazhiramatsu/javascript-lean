import Test262JSONCallbackMutation

/-! Execute the JSON algorithms over one evolving ordinary heap.
Keep the table of closures on caught exceptions and normal returns.
Even a caught Test262Error must have the modeled constructor. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONCallback
open Objects
open Values (Text)
open JSONMethodState (Info Harness isHarness harness)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

structure Invocation where
  value : Expr
  replacer : Expr := .term JSONStringValue.undef
  deriving Repr, Lean.ToExpr

abbrev Reply := Objects.Completion (Option Text) × World

def call (w : World) (a : Invocation) : Option Reply := do
  let (v,t) ← evaluate w a.value
  let (r,u) ← evaluate t a.replacer
  let (answer,h) ← JSONSetup.run (ops u.table u.heap) 64 0 u.heap v r .undef
  return (answer,{u with heap := h})

def Called (w : World) (a : Invocation) (out : Reply) :=
  ∃ v t r u answer h,
    evaluate w a.value = some (v,t) ∧ evaluate t a.replacer = some (r,u) ∧
    JSONSetup.Run (ops u.table u.heap) 64 0 u.heap v r .undef (answer,h) ∧
    out = (answer,{u with heap := h})

theorem called {s a out} (ok : call s a = some out) : Called s a out := by
  unfold call at ok
  obtain ⟨⟨v,t⟩,value,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨r,u⟩,replacer,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨answer,h⟩,ran,ok⟩ := bind_some_iff.mp ok
  exact ⟨v,t,r,u,answer,h,value,replacer,JSONSetup.run_iff.mp ran,(Option.some.inj ok).symm⟩

inductive Goal where
  | same (value : Option Text)
  | typeError
  | userError
  deriving Repr, Lean.ToExpr

inductive Statement where
  | decl (name : String) (expr : Expr)
  | edit (name : String) (op : Mutation) (expr : Expr)
  | test (args : Invocation) (want : Goal)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def step (s : World) : Statement → Option World
  | .decl name expr => declare s name expr
  | .edit name op expr => update s name op expr
  | .test args want => do
    let (answer,t) ← call s args
    match answer,want with
    | .normal value,.same expected =>
      guard (decide (value = expected))
      return t
    | .throwValue (.object i),.userError =>
      guard (isHarness t.heap i)
      return t
    | .typeError,.typeError => return t
    | _,_ => none

inductive Step (s : World) : Statement → World → Prop where
  | decl : Declaration s name expr t → Step s (.decl name expr) t
  | edit : Edited s name op expr t → Step s (.edit name op expr) t
  | same : Called s args (.normal result,t) → Step s (.test args (.same result)) t
  | userError : Called s args (.throwValue (.object i),t) → Harness t.heap i →
      Step s (.test args .userError) t
  | typeError : Called s args (.typeError,t) → Step s (.test args .typeError) t

theorem stepped {s x t} (ok : step s x = some t) : Step s x t := by
  cases x with
  | decl => exact .decl (declared ok)
  | edit => exact .edit (edited ok)
  | test a goal =>
    rw [step] at ok
    obtain ⟨⟨answer,u⟩,ran,ok⟩ := bind_some_iff.mp ok
    cases answer with
    | throwValue err =>
      cases err with
      | object i =>
        cases goal with
        | userError =>
          obtain ⟨_,created,last⟩ := bind_some_iff.mp ok
          cases last
          exact .userError (called ran) (harness (acceptedGuard created))
        | _ => cases ok
      | _ => cases goal <;> cases ok
    | typeError => cases goal <;> cases ok; exact .typeError (called ran)
    | normal item =>
      cases goal with
      | same expected =>
        obtain ⟨_,eq,last⟩ := bind_some_iff.mp ok
        have matchText := of_decide_eq_true (acceptedGuard eq)
        cases last
        cases matchText
        exact .same (called ran)
      | _ => cases ok

def run (s : World) : Program → Option World
  | [] => some s
  | x::xs => do run (← step s x) xs

inductive Sequence : World → Program → World → Prop where
  | nil : Sequence s [] s
  | cons : Step s x t → Sequence t xs u → Sequence s (x::xs) u

theorem executed {s p t} (ok : run s p = some t) : Sequence s p t := by
  induction p generalizing s with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    rw [run] at ok
    obtain ⟨u,first,rest⟩ := bind_some_iff.mp ok
    exact .cons (stepped first) (ih rest)

def check (p : Program) := (run initial p).isSome
def Verified (p : Program) := ∃ t, Sequence initial p t

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases r : run initial p with
  | none => rw [r] at ok; cases ok
  | some t => exact ⟨t,executed r⟩

end JsProof.Test262.JSONCallback

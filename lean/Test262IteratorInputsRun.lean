import Test262IteratorInputsInvoke

/-! Each statement starts with the state produced by its predecessor.
No expectation accepts an invocation of a dormant method. The bare
map expression also leaves a suspended helper in the trace. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorInputs
open Objects Values
open IteratorTrace (data)

inductive Wanted where
  | typeError
  | equal (v : Datum)
  | suspended
  deriving Repr, Lean.ToExpr

structure Statement where
  request : Request
  want : Wanted
  deriving Repr, Lean.ToExpr

def checkResult : Wanted → Result → Bool
  | .typeError,(.typeError,_) => true
  | .equal d,(.normal v,_) => Properties.same v (.primitive d)
  | .suspended,(.normal (.object i),t) =>
    match (data t.heap).frames.lookup i with
    | some ⟨_,_,.suspendedStart⟩ => true
    | _ => false
  | _,_ => false

inductive Observed : Wanted → Result → Prop where
  | rejected : Observed .typeError (.typeError,t)
  | same : Observed (.equal d) (.normal (.primitive d),t)
  | lazy : (data t.heap).frames.lookup i = some ⟨r,c,.suspendedStart⟩ →
      Observed .suspended (.normal (.object i),t)

theorem observed {w out} (ok : checkResult w out = true) : Observed w out := by
  unfold checkResult at ok
  split at ok
  · exact .rejected
  · have eq := (Properties.same_iff _ _).mp ok
    cases eq
    exact .same
  · split at ok
    · exact .lazy (by assumption)
    · cases ok
  · cases ok

def run (s : State) : List Statement → Option State
  | [] => some s
  | cmd :: rest => do
    let (v,t) ← invoke s cmd.request
    guard (!(data t.heap).invalid)
    guard (checkResult cmd.want (v,t))
    run t rest

inductive Steps : State → List Statement → State → Prop where
  | nil : Steps s [] s
  | cons : Invoked s cmd.request (v,t) → (data t.heap).invalid = false →
      Observed cmd.want (v,t) → Steps t rest u → Steps s (cmd :: rest) u

theorem steps {s cmds u} (ok : run s cmds = some u) : Steps s cmds u := by
  induction cmds generalizing s with
  | nil => cases ok; exact .nil
  | cons cmd rest ih =>
    obtain ⟨⟨v,t⟩,called,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,valid,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨_,hit,more⟩ := Assign.bind_some_iff.mp tail
    have clean := GeneratorMeta.guarded valid
    rw [Bool.not_eq_true'] at clean
    exact .cons (invoked called) clean
      (observed (GeneratorMeta.guarded hit)) (ih more)

structure Program where
  setup : Local
  commands : List Statement
  deriving Repr, Lean.ToExpr

def check (p : Program) := ((beginScript p.setup).bind (fun s => run s p.commands)).isSome

def Verified (p : Program) :=
  ∃ s u, beginScript p.setup = some s ∧ Steps s p.commands u

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases pre : beginScript p.setup with
  | none => rw [pre] at ok; cases ok
  | some s =>
    cases post : run s p.commands with
    | none => rw [pre,Option.bind_some,post] at ok; cases ok
    | some u => exact ⟨s,u,pre,steps post⟩

end JsProof.Test262.IteratorInputs

import Test262IteratorLiveMethods

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorLive
open Objects Values
open GeneratorMeta (V key guarded)
open Iteration.Helper (Request)

inductive Command where
  | request (q : Request) (arg : Option Datum) (want : Wanted)
  | replace (q : Request) (body : Option Body)
  | distinct (b : Bool)
  | read (property : String) (d : Datum)
  deriving Repr, Lean.ToExpr

def execute (s : State) : Command → Option State
  | .request q arg want => do
    let result ← perform s q (arg.toList.map Objects.Value.primitive)
    guard (expect want result)
    return {s with heap := result.2}
  | .replace q b => replace s q b
  | .distinct b => do
    guard (decide (decide (s.receiver ≠ s.handle.id) = b))
    return s
  | .read field d => do
    let (.normal x,t) ← Objects.get IteratorTrace.call s.heap s.receiver (key field)
      (.object s.receiver) s.heap.nodes.length | none
    guard (Properties.same x (.primitive d))
    return {s with heap := t}

inductive Executed (s : State) : Command → State → Prop where
  | request : Performed s q out → Expected want out →
      Executed s (.request q arg want) {s with heap := out.2}
  | replace : Replaced s q b t → Executed s (.replace q b) t
  | distinct : decide (s.receiver ≠ s.handle.id) = b → Executed s (.distinct b) s
  | read : Get IteratorTrace.call s.heap s.receiver (key field) (.object s.receiver)
      s.heap.nodes.length (.normal (.primitive d),t) →
      Executed s (.read field d) {s with heap := t}

theorem executed {s cmd t} (ok : execute s cmd = some t) : Executed s cmd t := by
  cases cmd with
  | request q arg want =>
    obtain ⟨out,ran,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,hit,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact .request (performed ran) (expected (guarded hit))
  | replace => exact .replace (replaced ok)
  | distinct =>
    obtain ⟨_,cmp,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact .distinct (of_decide_eq_true (guarded cmp))
  | read =>
    obtain ⟨⟨tag,z⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
    cases tag with
    | normal =>
      obtain ⟨_,cmp,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      cases (Properties.same_iff _ _).mp (guarded cmp)
      exact .read (get_iff.mpr got)
    | _ => cases rest

def run (s : State) : List Command → Option State
  | [] => some s
  | cmd :: cmds => (execute s cmd).bind (fun t => run t cmds)

inductive Steps : State → List Command → State → Prop where
  | nil : Steps s [] s
  | cons : Executed s cmd t → Steps t cmds endState → Steps s (cmd :: cmds) endState

theorem steps {s cmds t} (ok : run s cmds = some t) : Steps s cmds t := by
  induction cmds generalizing s with
  | nil => cases ok; exact .nil
  | cons cmd cmds ih =>
    obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (executed first) (ih rest)

structure Program where
  definition : Definition
  explicitThis : Option Datum
  commands : List Command
  deriving Repr, Lean.ToExpr

def Program.self (p : Program) : V :=
  match p.explicitThis with
  | some v => .primitive v
  | none => .object IteratorPlan.iterCtor

def evaluate (p : Program) : Option State := do
  let s ← setup p.definition
  let t ← capture s p.self
  run t p.commands

def check (p : Program) := (evaluate p).isSome
def Verified (p : Program) :=
  ∃ s t u, setup p.definition = some s ∧ Captured s t ∧ Steps t p.commands u

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ran : evaluate p with
  | none => rw [ran] at ok;cases ok
  | some u =>
    obtain ⟨s,declared,rest⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨t,built,done⟩ := Assign.bind_some_iff.mp rest
    exact ⟨s,t,u,declared,captured built,steps done⟩

end JsProof.Test262.IteratorLive

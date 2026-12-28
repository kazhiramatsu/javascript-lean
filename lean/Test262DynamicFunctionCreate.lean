import Test262DynamicFunctionCall

/-! A host policy observes the converted parameters and body before
the grammar is examined. The ordinary Script profile assumes that
the host permits string compilation. A host denial stays distinct
from syntax errors and abrupt argument conversions. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicFunction
open Objects.DynamicFunction

inductive Form where
  | call | construct
  deriving Repr, Lean.ToExpr

def newTarget : Form → Option Objects.ObjectId
  | .call => none
  | .construct => some FunctionGate.functionId

def target (mode : Form) := (newTarget mode).getD FunctionGate.functionId

theorem ordinary_target (mode : Form) : target mode = FunctionGate.functionId := by
  cases mode <;> rfl

structure Builder where
  mode : Form
  args : List Argument
  deriving Repr, Lean.ToExpr

inductive Creation where
  | created (f : Code)
  | syntaxError
  | thrown (v : Scalar)
  | denied

abbrev Host := Source → Bool
def allow : Host := fun _ => true

def finish (host : Host) (mode : Form) (src : Source) : Option Creation := do
  if !host src then return .denied
  match ← compile src with
  | .syntaxError => return .syntaxError
  | .function f =>
    let _ ← FunctionInstance.resolves base (target mode) DescriptorScripts.prototypeKey
      FunctionGate.proto
    return .created f

theorem installed_function {mode : Form} {src : Source} {f : Code}
    (ok : compile src = some (.function f)) : finish allow mode src = some (.created f) := by
  rw [finish,ok,ordinary_target]
  rfl

theorem host_first {host : Host} (mode : Form) {src : Source} (denied : host src = false) :
    finish host mode src = some .denied := by
  rw [finish,denied]; rfl

def construct (host : Host) (s : Trace) (builder : Builder) : Option (Creation × Trace) := do
  match ← converted s builder.args with
  | (.abrupt e,t) => return (.thrown e,t)
  | (.ok src,t) => return (← finish host builder.mode src,t)

inductive Created (s : Trace) (builder : Builder) : Creation → Trace → Prop where
  | failed : Prepared argument toText s builder.args (.abrupt e,t) →
      Created s builder (.thrown e) t
  | invalid : Prepared argument toText s builder.args (.ok src,t) →
      compile src = some .syntaxError → Created s builder .syntaxError t
  | normal : Prepared argument toText s builder.args (.ok src,t) →
      compile src = some (.function f) → Created s builder (.created f) t

theorem construct_iff {s b r t} :
    construct allow s b = some (r,t) ↔ Created s b r t := by
  unfold construct
  constructor
  · intro yes
    obtain ⟨⟨out,u⟩,run,next⟩ := Objects.Assign.bind_some_iff.mp yes
    cases out with
    | abrupt => cases next; exact .failed (converted_iff.mp run)
    | ok src =>
      obtain ⟨response,done,eq⟩ := Objects.Assign.bind_some_iff.mp next
      cases eq
      cases parsed : compile src with
      | none => rw [finish,parsed] at done; cases done
      | some c =>
        cases c with
        | syntaxError =>
          rw [finish,parsed] at done; cases done
          exact .invalid (converted_iff.mp run) parsed
        | function =>
          rw [installed_function parsed] at done; cases done
          exact .normal (converted_iff.mp run) parsed
  · intro proof
    cases proof with
    | failed ev => rw [converted_iff.mpr ev]; rfl
    | invalid ev parsed =>
      apply Objects.Assign.bind_some_iff.mpr
      refine ⟨_,converted_iff.mpr ev,Objects.Assign.bind_some_iff.mpr
        ⟨.syntaxError,?_,rfl⟩⟩
      rw [finish,parsed]; rfl
    | normal ev parsed =>
      exact Objects.Assign.bind_some_iff.mpr ⟨_,converted_iff.mpr ev,
        Objects.Assign.bind_some_iff.mpr ⟨_,installed_function parsed,rfl⟩⟩

theorem Created.deterministic {s b r t r' t'} (x : Created s b r t)
    (y : Created s b r' t') : r = r' ∧ t = t' :=
  Prod.mk.inj (Option.some.inj ((construct_iff.mpr x).symm.trans (construct_iff.mpr y)))

theorem denied_unreachable {s b t} : ¬ Created s b .denied t := by
  intro bad; cases bad

end JsProof.Test262.DynamicFunction

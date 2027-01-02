import FlowBlockRedeclareSwitch

/-!
A declaration-only statement preserves the preceding directive value.
The original block profile uses a projected undefined value for switch.
The separate diagnostic keeps the Annex B unused sentinel distinct
without changing execution of any heap operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockRedeclareComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open GeneratorMeta (V key)
open BlockRedeclare (ScriptState fnValue data post own expected leaked expectedResult clause)
open Completions (Scalar)
open Completions.Flow (Clause)
variable {s t u : ScriptState} {strict fallback : Bool} {x : String}
  {p : BlockRedeclare.Program} {v : Scalar}

def install (p : BlockRedeclare.Program) : Code ScriptState Unit :=
  (scan p.global).bind fun
  | some .functionDecl => create p.name
  | some .variableDecl => EvalGlobalComposition.declare p.name false
  | none => .blocked "missing declaration"

theorem install_eq (p : BlockRedeclare.Program) :
    store (install p) origin =
      match BlockRedeclare.collapse p.global with
      | some .functionDecl => BlockRedeclare.createFn p.name
      | some .variableDecl => BlockRedeclare.variableState p.name
      | none => none := by
  rw [install,store_continue (scan_eq ..)]
  cases BlockRedeclare.collapse p.global with
  | none => rfl
  | some d =>
    cases d with
    | functionDecl => exact create_eq _
    | variableDecl => exact EvalGlobalComposition.declare_eq ..

def execute (strict : Bool) : BlockRedeclare.Program → Code ScriptState Unit
  | .branch fallback => switch strict fallback
  | p => install p

theorem execute_eq (strict p) :
    store (execute strict p) origin = BlockRedeclare.evaluate strict p := by
  cases p with
  | branch => exact switch_eq ..
  | ordinary => exact install_eq (.ordinary _ _)
  | blockVar => exact install_eq (.blockVar _)
  | dormant => exact install_eq (.dormant _)

def run (strict : Bool) (p : BlockRedeclare.Program) : Code ScriptState Scalar :=
  (Flow.Plan.done (BlockRedeclare.directive strict)).bind fun prior =>
    (execute strict p).bind fun _ =>
      .done (Completions.append prior p.last).asValue

theorem run_iff : Trace (run strict p) origin v t ↔
    BlockRedeclare.evaluate strict p = some t ∧ BlockRedeclare.result strict p = v := by
  rw [run,bind_iff]
  constructor
  · rintro ⟨_,_,first,next⟩
    obtain ⟨rfl,rfl⟩ := done_iff.mp first
    obtain ⟨_,path,last⟩ := then_iff.mp next
    obtain ⟨answer,rfl⟩ := done_iff.mp last
    exact ⟨(execute_eq ..).symm.trans (store_trace.mp path),answer⟩
  · rintro ⟨path,rfl⟩
    exact ⟨_,_,done_iff.mpr ⟨rfl,rfl⟩,then_iff.mpr ⟨_,
      store_trace.mpr ((execute_eq ..).trans path),done_iff.mpr ⟨rfl,rfl⟩⟩⟩

theorem ordinary {a b} :
    Trace (execute strict (.ordinary a b)) origin () t ↔ BlockRedeclare.Defined "f" t := by
  rw [Trace,store_trace,execute_eq,BlockRedeclare.order_invariant]

theorem final (strict p) : Trace (run strict p) origin (expectedResult strict p) (post strict p) :=
  run_iff.mpr ⟨BlockRedeclare.finished strict p,(BlockRedeclare.trace strict p).output⟩

theorem postcondition (hit : Trace (run strict p) origin v t) :
    t = post strict p ∧ v = expectedResult strict p ∧ own t p.name = expected strict p ∧
      ∀ x ∈ leaked p, own t x = none := by
  obtain ⟨rfl,rfl⟩ := unique hit (final strict p)
  exact ⟨rfl,rfl,(BlockRedeclare.trace strict p).installed,(BlockRedeclare.trace strict p).absent⟩

end JsProof.Test262.BlockRedeclareComposition

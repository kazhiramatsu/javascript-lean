import FlowTryCompletionAccess

/-!
The finalizer's break or continue transfers control with an optional
value. An expression after that jump and an expression after the try
statement would each set a flag if evaluated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryCompletionComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow protect)
open Values (Datum)
open GeneratorMeta (V)
open TryCompletion (Attempt Transfer Probe base xKey hooks)
variable {s t : World} {q : Probe} {r : TryFlow.Result V}

variable {x y : Block World V} {a b : TryCompletion.Action}

theorem followed (left : Implements x a) (right : Implements y b) :
    Implements (follow x y) (TryCompletion.sequence a b) := by
  intro w
  rw [TryFlowComposition.follow_eq left right,TryFlowComposition.append,TryCompletion.sequence]
  apply continue_eq
  rintro ⟨first,t⟩
  cases first with
  | normal slot =>
    cases slot <;> dsimp only <;> cases b t <;> rfl
  | _ => rfl

def value (d : Datum) : Block World V := .done (.normal (some (.primitive d)))
def jump (k : Transfer) : Block World V := .done (k.raw none)
def markDead (d : Datum) : Block World V :=
  .read fun s => .write {s with deadRan := true} (value d)
def rescue (d : Datum) (_ : V) : Block World V :=
  .read fun s => .write {s with caught := true} (value d)

def before (slot : Option Datum) (k : Transfer) :=
  match slot with
  | none => jump k
  | some d => follow (value d) (jump k)

def cleanup (p : Script) := follow (before p.carry p.transfer) (markDead p.unreachable)

theorem jump_eq (slot : Option Datum) (k : Transfer) :
    Implements (before slot k) (TryCompletion.beforeJump slot k) := by
  cases slot with
  | none => intro s; rfl
  | some d => exact followed (fun _ => rfl) (fun _ => rfl)

theorem cleanup_eq (p : Script) : Implements (cleanup p) p.cleanup :=
  followed (jump_eq p.carry p.transfer) (fun _ => rfl)

theorem jumps (p : Script) (s : World) :
    Trace (cleanup p) s (p.transfer.raw (p.carry.map Objects.Value.primitive)) s :=
  trace_iff.mpr ((cleanup_eq p s).trans (TryCompletion.jumps p s))

def protectedCode (p : Script) : Block World V :=
  protect .undef (attempt p.body) (some (rescue p.rescue)) (some (cleanup p))

theorem protected_eq (p : Script) : Implements (protectedCode p) p.protectedBody := by
  have handles : TryFlowComposition.Handles (some (rescue p.rescue))
      (some (TryCompletion.handler p.rescue)) := by intro v s; rfl
  have cleans : TryFlowComposition.Cleans (some (cleanup p)) (some p.cleanup) := cleanup_eq p
  exact TryFlowComposition.protect_eq (attempt_eq p.body) handles cleans .undef

def afterTry : Option Datum → Block World V
  | some d => markDead d
  | none => .done (.normal none)

def block (p : Script) := follow (value p.prior) (follow (protectedCode p) (afterTry p.trailing))

theorem block_eq (p : Script) : Implements (block p) p.block := by
  unfold block TryCompletion.Script.block
  apply followed (fun _ => rfl)
  apply followed (protected_eq p)
  cases p.trailing <;> intro s <;> rfl

end JsProof.Test262.TryCompletionComposition

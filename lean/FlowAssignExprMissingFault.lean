import FlowAssignExprCore
import FlowObjectAccept
import Test262CompoundMissing

/-!
An unbound RHS has its own ResolveBinding and GetValue continuations.
They run only on demand. A skipped RHS produces a normal completion,
which cannot serve as the expected ReferenceError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.CompoundMissingComposition
open Values Objects CompoundMissing
open GeneratorMeta (V flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions)
open Flow (Runs)
open Flow.ObjectEffect (normal inspect require prepare lift next)
open ObjectBox (World State)
open Objects.Compound.Env (Record)
open CompoundEnv (initial referenceError)
variable {strict : Bool} {h t : World} {f : Fault} {test : CompoundMissing.Test}
  {r : Objects.Completion V} {p : CompoundMissing.Program}

abbrev Code := Flow.Plan World Empty Unit
abbrev Runtime := Flow.System World Empty Unit
abbrev expansion : Flow.Expansion World Empty Unit := Empty.elim

variable {sys : Runtime}

def absent (strict : Bool) (x : String) : Code (Objects.Completion V) :=
  let c := ctx strict x
  next (lift fun h => Objects.Compound.Env.resolve c h []) fun ref =>
    next (lift fun t => Objects.Compound.Env.read c t ref) fun pair =>
      .done (.normal pair.2)

theorem absent_impl {x : String} {hint : Option Text} :
    Flow.Effect.Implements sys (absent strict x) (fun h => unbound strict x h hint) := by
  unfold absent unbound
  dsimp only
  apply Flow.ObjectEffect.chain (Flow.ObjectEffect.atomic _)
  intro ref
  apply Flow.ObjectEffect.chain (Flow.ObjectEffect.atomic _)
  intro pair
  exact Flow.Effect.Implements.done _

def parts (strict : Bool) (f : Fault) :
    Flow.AssignExpr.Parts State Empty Unit (Option Record) Record :=
  let a := Flow.AssignExpr.parts (f.actions strict)
  match f with
  | .lhs .. => a
  | .rhs _ _ _ x => { a with rhs := fun _ => absent strict x }

theorem parts_ok : Flow.AssignExpr.Matches sys (f.actions strict) (parts strict f) := by
  cases f with
  | lhs => exact Flow.AssignExpr.matches_parts
  | rhs =>
    exact ⟨Flow.ObjectEffect.atomic _,fun _ => Flow.ObjectEffect.atomic _,
      fun hint => absent_impl (hint := hint),fun _ _ _ => Flow.ObjectEffect.atomic _,
      fun _ _ => Flow.ObjectEffect.atomic _⟩

def fault (strict : Bool) (f : Fault) : Code (Objects.Completion V) :=
  Flow.AssignExpr.compile (f.actions strict) (parts strict f) f.op

theorem fault_iff : Runs sys (fault strict f) h r t ↔
    Objects.Compound.Executes (f.actions strict) f.op h (r,t) :=
  Flow.AssignExpr.compile_iff parts_ok

theorem run_iff : Runs sys (fault strict f) f.start r t ↔ f.run strict = some (r,t) :=
  fault_iff.trans Objects.Compound.run_iff.symm

theorem demanded_iff : Runs sys (fault strict f) f.start (.throwValue (referenceError f.start).1)
    (referenceError f.start).2 ↔ f.Demanded :=
  run_iff.trans exact_iff

theorem skipped {x y : String} {old : V} {op : Operator} (skip : op.skip old = true) :
    Runs sys (fault strict (.rhs x old op y)) (ObjectBox.put initial "outer" old)
      (.normal old) (ObjectBox.put initial "outer" old) :=
  run_iff.mpr (rhs_skipped skip)

end JsProof.Test262.CompoundMissingComposition

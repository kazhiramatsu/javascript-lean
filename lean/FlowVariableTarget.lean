import FlowObjectAssignment
import Test262AssignmentVariable

/-!
Use the same assignment compilation for identifier and property targets.
The right-hand side can be an entire assignment chain or a request that
changes another object, including a deletion in the same realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.VariableComposition
open Objects AssignmentVariable
open ObjectBox (World State)
open Flow.Effect (Implements)
open Flow.ObjectEffect (Code Operation lift atomic assign assignment)
open GeneratorMeta (V)

variable {Q R : Type} {sys : Flow.System World Q R} {strict : Bool}
  {rhs : Code State Q R V} {eval : Operation State V}

def target (strict : Bool) (p : Target) (rhs : Code State Q R V) : Code State Q R V :=
  match p with
  | .binding x =>
    assign (lift (fun h => Compound.Env.resolve (ctx strict x) h scope)) (fun _ => none)
      (fun _ => rhs) (fun ref v => lift fun h => Assignment.Env.write (ctx strict x) global h ref v)
  | .member x k =>
    assign (lift (Compound.Property.resolve (receiver strict x) (CompoundAccess.constant k)))
      (fun _ => none) (fun _ => rhs)
      (fun ref v => lift fun h => Assignment.Property.write CompoundAccess.plain strict h ref v)

theorem target_exact (p : Target) (right : Implements sys rhs eval) :
    Implements sys (target strict p rhs) (p.assign strict eval) := by
  cases p with
  | binding x =>
    apply assignment (a := binding strict x eval) (rhs := fun _ => rhs) (atomic _) (fun _ => right)
    intro ref v; exact atomic _
  | member x k =>
    apply assignment (a := member strict x k eval) (rhs := fun _ => rhs) (atomic _) (fun _ => right)
    intro ref v; exact atomic _

def chain (strict : Bool) (value : Atom) : List Target → Code State Q R V
  | [] => lift (value.get strict)
  | p::ps => target strict p (chain strict value ps)

theorem chain_exact (strict : Bool) (value : Atom) (ps : List Target) :
    Implements sys (chain strict value ps) (AssignmentVariable.chain strict value ps) := by
  induction ps with
  | nil => exact atomic _
  | cons p ps ih => exact target_exact p ih

theorem evaluated_iff {h t : World} {v : V} {e : AssignmentVariable.Expr} :
    Flow.Runs sys (chain strict e.value e.targets) h (.normal v) t ↔
      e.Evaluated strict h v t :=
  (chain_exact _ _ _).trans chain_iff

end JsProof.Test262.VariableComposition

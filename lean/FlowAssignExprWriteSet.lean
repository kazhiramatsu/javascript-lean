import FlowAssignExprArithmetic
import FlowObjectAccept
import Test262CompoundWrite

/-!
Strict assignment to a closed, read-only or accessor-backed property.
Only a normal [[Set]] returning false can witness the rejected write.
Exceptions in the getter or conversion cannot discharge this obligation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.CompoundWriteComposition
open Values Objects CompoundWrite
open GeneratorMeta (V flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions)
open Flow (Runs)
open Flow.ObjectEffect (normal inspect require prepare lift next)
open ObjectBox (World State)
variable {p : CompoundWrite.Program} {h t : World} {b : Branch} {old v : V}

abbrev Code := Flow.Plan World Empty Unit
abbrev Runtime := Flow.System World Empty Unit
abbrev expansion : Flow.Expansion World Empty Unit := Empty.elim
variable {sys : Runtime}

def getValue (p : CompoundWrite.Program) : Code (Objects.Completion V) :=
  lift p.read

theorem get_iff : Runs sys (getValue p) h (.normal v) t ↔
    Get call h target p.key obj h.nodes.length (.normal v,t) :=
  Runs.action_iff.trans Objects.get_iff.symm

def arithmetic (old rhs : V) : Operator → Code (Objects.Completion V)
  | .binary op => Flow.AssignExpr.calculate Compound.arithmetic op old rhs
  | _ => .done (.normal rhs)

theorem arithmetic_iff {rhs : V} {op : Operator} {r : Objects.Completion V} :
    Runs sys (arithmetic old rhs op) h r t ↔ compute h old rhs op = some (r,t) := by
  cases op with
  | binary op => exact Flow.AssignExpr.calculated
  | _ => exact Flow.Effect.Implements.done _

def reject (p : CompoundWrite.Program) (v : V) : Code Branch :=
  normal (lift fun u => Objects.set call u target p.key v obj u.nodes.length) fun ok =>
    if ok then .blocked "assignment unexpectedly succeeded" else .done .rejected

theorem reject_iff : Runs sys (reject p v) h b t ↔
    Set call h target p.key v obj h.nodes.length (.normal false,t) ∧ b = .rejected := by
  rw [reject,Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨ok,_,put,done⟩
    cases ok <;> cases done
    exact ⟨Objects.set_iff.mpr (Runs.action_iff.mp put),rfl⟩
  · rintro ⟨put,rfl⟩
    exact ⟨false,_,Runs.action_iff.mpr (Objects.set_iff.mp put),.done⟩

def update (p : CompoundWrite.Program) : Code Branch :=
  normal (getValue p) fun old =>
    if p.op.skip old then .done (.skipped old)
    else normal (arithmetic old p.rhs p.op) (reject p)

theorem update_iff : Runs sys (update p) h b t ↔ Reached p h b t := by
  rw [update,Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨old,_,get,rest⟩
    split at rest
    next yes => cases rest; exact .skipped (get_iff.mp get) yes
    next no =>
      obtain ⟨_,_,op,wrote⟩ := Flow.ObjectEffect.normal_iff.mp rest
      obtain ⟨put,rfl⟩ := reject_iff.mp wrote
      exact .rejected (get_iff.mp get) (Bool.eq_false_iff.mpr no)
        (arithmetic_iff.mp op) put
  · intro reached
    cases reached with
    | skipped get short =>
      refine ⟨_,_,get_iff.mpr get,?_⟩
      rw [short]; exact .done
    | rejected get no op wrote =>
      refine ⟨_,_,get_iff.mpr get,?_⟩
      rw [no]
      exact Flow.ObjectEffect.normal_iff.mpr
        ⟨_,_,arithmetic_iff.mpr op,reject_iff.mpr ⟨wrote,rfl⟩⟩

theorem actual (reached : Runs sys (update p) h b t) :
    Flow.VM.Trace expansion
      (Flow.VM.start (Flow.AssignExpr.compile p.actions
        (Flow.AssignExpr.usingArithmetic p.actions Compound.arithmetic) p.op) h)
      (Flow.VM.start (.done (b.out t).1) (b.out t).2) :=
  (Flow.AssignExpr.trace_iff (Flow.AssignExpr.arithmetic_parts
    (a := p.actions) (m := Compound.arithmetic) (fun _ _ _ _ => rfl))).mpr
    (update_iff.mp reached).executed

end JsProof.Test262.CompoundWriteComposition

import FlowWithScopeTailObserve

/-!
The prefix includes the structural edit. The ordinary interpreter
cannot move past this precise cursor. A separate continuation checks
all admissible schedules, without interpreting a blocked plan as a
successful completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeTailComposition
open WithScopeTail
open WithScope (Stmt Atom)
open GeneratorMeta (V)
open Flow.Linear (Code effect fetch)
variable {s t : Writes} {ctx : WithScopeTail.Context} {p : WithScopeTail.Plan}
  {m n : WithScope.Machine} {order : List String} {x : String}

open WithScopeComposition (interpreter Initial initial_iff edge_iff visit_iff)

theorem reached_iff : Reaches m n ↔
    Flow.Visits interpreter.machine.expand (Flow.SmallStep.start WithScope.Machine) m () n := by
  rw [visit_iff]
  constructor
  · intro path
    induction path with
    | here => exact ⟨_,.here⟩
    | more step _ ih =>
      obtain ⟨_,tail⟩ := ih
      exact ⟨_,.next (edge_iff.mpr step) tail⟩
  · rintro ⟨_,path⟩
    induction path with
    | here => exact .here
    | next edge _ ih => exact .more (edge_iff.mp edge) ih

theorem cursor_iff {c : Cursor} :
    interpreter.Stuck c.machine ↔ WithScope.step c.machine = none := by
  change (_ ∧ WithScopeComposition.advance c.machine = none) ↔ _
  rw [WithScopeComposition.advance_eq]
  exact ⟨And.right,fun h => ⟨rfl,h⟩⟩

def Paused (m : WithScope.Machine) (c : Cursor) :=
  Flow.Visits interpreter.machine.expand (Flow.SmallStep.start WithScope.Machine) m () c.machine ∧
    interpreter.Stuck c.machine

theorem halted {c : Cursor} (stop : Paused m c) :
    ¬ Flow.Runs interpreter.machine (Flow.SmallStep.start WithScope.Machine) m () n := by
  obtain ⟨_,path⟩ := visit_iff.mp stop.1
  exact path.no_result stop.2

def Checked (prog : WithScope.Program) :=
  ∃ m, ∃ plan : WithScopeTail.Plan, Initial prog m ∧ Paused m plan.cursor ∧
    prepare plan.cursor = some plan ∧ Every plan

theorem checked_iff {prog : WithScope.Program} : Checked prog ↔ Success prog := by
  constructor
  · rintro ⟨m,plan,h,⟨site,stuck⟩,prep,all⟩
    exact ⟨m,plan,initial_iff.mp h,reached_iff.mpr site,cursor_iff.mp stuck,prep,every_iff.mp all⟩
  · rintro ⟨m,plan,h,site,stuck,prep,all⟩
    exact ⟨m,plan,initial_iff.mpr h,⟨reached_iff.mp site,cursor_iff.mpr stuck⟩,prep,every_iff.mpr all⟩

def Pass (strict : Bool) (src : String) :=
  strict = false ∧ ∃ ts p, LexedWith WithScope.lexAll strict src ts ∧
    WithScope.parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {src : String} : Pass strict src ↔ WithScopeTail.Pass strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => checked_iff

theorem pass {src header body : String} {ts : WithScope.Tokens} {prog : WithScope.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : WithScope.lexAll body = .ok ts) (read : WithScope.parse ts = some prog)
    (evaluated : check prog = true) : Pass false (script false src) :=
  pass_iff.mpr (WithScopeTail.pass bind comment lex read evaluated)

theorem schedule {prog : WithScope.Program} (ok : Checked prog) :
    ∃ m plan, Initial prog m ∧ Paused m plan.cursor ∧ prepare plan.cursor = some plan ∧
    ∀ order, Schedule plan.keys order → ∃ s, Recorded plan.ctx order s ∧
      (∀ w ∈ s, plan.ctx.Safe w) ∧ ∀ v, Observed plan s v := by
  obtain ⟨m,plan,h,stop,setup,_,all⟩ := ok
  refine ⟨m,plan,h,stop,setup,?_⟩
  intro order select
  obtain ⟨_,_,s,ran,obs⟩ := all order select
  exact ⟨s,ran,fun _ hit => safe ran hit,obs⟩

end JsProof.Test262.WithScopeTailComposition

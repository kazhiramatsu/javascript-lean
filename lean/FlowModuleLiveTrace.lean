import FlowModuleLiveCommand
import FlowModuleLiveDeclare

/-!
A unit executes its command list in the shared binding store. Keep
the full intermediate state both between units and between operands.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleLiveComposition
open ModuleLive (Location Slot Env V slot put UnitSource Graph Cmd)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

def body (db : Modules.Table) (owner : String) :=
  Flow.Series.compile (command db owner)

def unitPlan (db : Modules.Table) (src : UnitSource) := body db src.name src.code

def compile (db : Modules.Table) := Flow.Series.compile (unitPlan db)

def Trace (db : Modules.Table) (s : Env) (graph : Graph) (t : Env) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (compile db graph) s) (Flow.VM.start (.done ()) t)

variable {db : Modules.Table} {owner : String} {s t : Env} {g h : Graph} {src : UnitSource}
  {xs ys : ModuleLive.Code}

theorem command_iff {c : Cmd} :
    Runs machine (command db owner c) s () t ↔ ModuleLive.step db owner s c = some t := by
  rw [Flow.Linear.runs_iff,command_eq]
  cases ModuleLive.step db owner s c with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some u => constructor <;> intro h <;> cases h <;> rfl

theorem observes {l r : ModuleLive.Expr} {expected : Bool}
    (run : Runs machine (command db owner (.observe expected l r)) s () t) :
    ∃ left mid right, Runs machine (expression db owner l) s (.value left) mid ∧
      Runs machine (expression db owner r) mid (.value right) t ∧ left.same right = expected := by
  obtain ⟨left,mid,right,first,next,ok⟩ := ModuleLive.observes (command_iff.mp run)
  exact ⟨left,mid,right,expression_iff.mpr first,expression_iff.mpr next,ok⟩

theorem caught {op : ModuleLive.Operation} {err : Runtime.Error} :
    Runs machine (command db owner (.throws err op)) s () t ↔
    Runs machine (perform db owner op) s (.raised err) t := by
  rw [command_iff,Flow.Linear.runs_iff,perform_eq]
  constructor
  · exact ModuleLive.caught
  · intro raised
    rw [ModuleLive.step,raised]
    change (guard (err == err) >>= fun _ => some t : Option Env) = _
    have same : (err == err) = true := decide_eq_true rfl
    rw [same]
    rfl

theorem body_iff : Runs machine (body db owner xs) s () t ↔ ModuleLive.Steps db owner s xs t :=
  (Flow.Series.execute (run := ModuleLive.step db owner) command_iff).trans
    ⟨ModuleLive.steps,ModuleLive.Steps.result⟩

theorem body_append : Runs machine (body db owner (xs ++ ys)) s () t ↔
    ∃ u, Runs machine (body db owner xs) s () u ∧ Runs machine (body db owner ys) u () t :=
  Flow.Series.append

theorem unit_iff : Runs machine (unitPlan db src) s () t ↔
    ModuleLive.execute db src s = some t :=
  Flow.Series.execute (run := ModuleLive.step db src.name) command_iff

theorem trace_iff : Trace db s g t ↔ ModuleLive.Runs db s g t :=
  Flow.VM.execution_iff.trans <|
    (Flow.Series.execute (run := fun q u => ModuleLive.execute db u q) unit_iff).trans
      ⟨ModuleLive.runs,ModuleLive.Runs.result⟩

theorem append : Trace db s (g ++ h) t ↔
    ∃ mid, Trace db s g mid ∧ Trace db mid h t := Flow.Series.trace_append

theorem Trace.unique {u : Env} (a : Trace db s g t) (b : Trace db s g u) : t = u :=
  ModuleLive.Runs.unique (trace_iff.mp a) (trace_iff.mp b)

end JsProof.Test262.ModuleLiveComposition

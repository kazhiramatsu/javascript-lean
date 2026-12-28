import Test262VariableHoistReadback
import Test262TryLoopTrace

/-!
Discover declarations across both sides of a catch and after abrupt loop exits. Track which declarations the runtime reaches. Bare declarations perform no initialization at this point.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableHoist
open Objects
open GeneratorMeta (key)

inductive Layout where
  | bare (k : Key)
  | inside (body recovery : Layout)
  | header (k : Key)
  | afterBreak (k : Key)
  | once (k : Key)
  deriving Repr, DecidableEq, Lean.ToExpr

def declarations : Layout → List Key
  | .bare k | .header k | .afterBreak k | .once k => [k]
  | .inside b c => declarations b ++ declarations c

def reached : Layout → List Key
  | .bare k | .header k | .once k => [k]
  | .afterBreak _ => []
  | .inside b _ => reached b

theorem reached_bound {x tree} (hit : x ∈ reached tree) : x ∈ declarations tree := by
  induction tree with
  | bare | header | once => exact hit
  | afterBreak => cases hit
  | inside _ _ ih _ => exact List.mem_append_left _ (ih hit)

theorem catch_bound {x c} (b) (hit : x ∈ declarations c) :
    selfAssign x (allocate false (declarations (.inside b c))) =
      success (allocate false (declarations (.inside b c))) :=
  self_bound (binding_iff.mpr (List.mem_append_right _ hit))

theorem after_break_bound (x) :
    reached (.afterBreak x) = [] ∧
    selfAssign x (allocate false (declarations (.afterBreak x))) =
      success (allocate false (declarations (.afterBreak x))) :=
  ⟨rfl,self_bound (binding_iff.mpr (.head _))⟩

def stop : Action := fun g => some (.stop none none,g)

def forever (body : Action) : TryLoop.Loop Object Objects.Value :=
  ⟨fun _ => some true,body,some⟩

def once : TryLoop.Loop Object Objects.Value := ⟨fun _ => some false,TryFlow.empty,some⟩

theorem stops (tail : Action) (g : Object) :
    TryLoop.Trace (forever (BlockAbrupt.follow stop tail)) 1 true .undef g
      (.normal (some .undef),g) :=
  .done (.exit (e := .stop none none) rfl rfl rfl)

theorem one_iteration (g : Object) :
    TryLoop.Trace once 2 false .undef g (.normal (some .undef),g) :=
  .more (.more (e := .normal none) rfl rfl rfl rfl) (.done (.stopped rfl))

def execute : Layout → Action
  | .bare _ => TryFlow.empty
  | .inside b c => TryFlow.run .undef (execute b) (some (fun _ => execute c)) none
  | .once _ => once.run 2 false .undef
  | .header _ => BlockAbrupt.follow TryFlow.empty ((forever stop).run 1 true .undef)
  | .afterBreak _ => (forever (BlockAbrupt.follow stop TryFlow.empty)).run 1 true .undef

def slot : Layout → Option Objects.Value
  | .bare _ => none
  | _ => some .undef

theorem no_effect (l : Layout) (g) :
    execute l g = some (.normal (slot l),g) := by
  induction l with
  | bare | header | afterBreak | once => rfl
  | inside b c ih _ =>
    rw [execute,TryFlow.run,ih]
    cases b <;> rfl

theorem bare_does_not_initialize (k) (g : Object) (d) (had : g.own k = some d) :
    ∃ out t, execute (.bare k) g = some (out,t) ∧ t.own k = some d :=
  ⟨_,_,no_effect _ _,had⟩

end JsProof.Test262.VariableHoist

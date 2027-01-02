import JModelRelationField
import FlowSeries

/-!
All declarations are instantiated before the first statement.
Statement execution can then split at any boundary without
reinitializing a variable, allocating closures twice or losing effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.OperandOrder
open Test262 Test262.RelationOrder Objects
open Flow.Linear (Code machine insist insisting fetch fetching)
open Flow.ObjectEffect (next lift atomic chain)
open Flow.Effect (Implements)
variable {h s t u : RelationOrder.Store} {strict : Bool}
  {b : Binary} {l r v : RelationOrder.V} {a : Bool} {e : Caught}
  {p : RelationOrder.Program} {src : String}

variable {op : RelationOrder.Statement} {q : RelationOrder.Program}

def enter (op : RelationOrder.Statement) : Step :=
  .read fun h => .write (hoist h op) (.done ())

theorem declarations :
    Flow.Runs machine (Flow.Series.compile enter p) h () t ↔ p.foldl hoist h = t := by
  induction p generalizing h with
  | nil => exact Flow.Series.empty
  | cons op rest ih =>
    rw [Flow.Series.cons,List.foldl_cons]
    constructor
    · rintro ⟨s,first,tail⟩
      rw [enter,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff] at first
      cases first.2
      exact ih.mp tail
    · intro ok; exact ⟨_,.read (.write .done),ih.mpr ok⟩

def declare (id : String) (expr : Atom) : Step :=
  normal (single expr) fun v => .read fun s => .write (RelationOrder.bind s id v) (.done ())

theorem declare_iff {id : String} {x : Atom} :
    Flow.Runs machine (declare id x) h () t ↔
      exec h (.declare id (some x)) = some t := by
  rw [declare,normal_iff]
  constructor
  · rintro ⟨v,s,ran,rest⟩
    rw [Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff] at rest
    cases rest.2
    exact Assign.bind_some_iff.mpr ⟨_,Flow.Runs.action_iff.mp ran,rfl⟩
  · intro ok
    obtain ⟨⟨result,s⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal value =>
      cases done
      exact ⟨_,_,Flow.Runs.action_iff.mpr hit,.read (.write .done)⟩
    | _ => cases done

def command : RelationOrder.Statement → Step
  | .function .. | .declare _ none => .done ()
  | .declare id (some x) => declare id x
  | .put id field rhs => put id field rhs
  | .test test => verify test
  | .attempt expr clause => attempt expr clause

theorem executes : Flow.Runs machine (command op) h () t ↔ Executed h op t := by
  cases op with
  | test => exact verified
  | attempt => exact caught
  | put => exact put_iff
  | function =>
    exact ⟨fun ok => congrArg some (Flow.Runs.done_iff.mp ok).2,fun eq => by cases eq; exact .done⟩
  | declare id x =>
    cases x with
    | some => exact declare_iff
    | none =>
      exact ⟨fun ok => congrArg some (Flow.Runs.done_iff.mp ok).2,fun eq => by cases eq; exact .done⟩

theorem statements :
    Flow.Runs machine (Flow.Series.compile command p) h () t ↔
    ComputedAccess.Steps Executed h p t := by
  induction p generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun steps => by cases steps; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,step,tail⟩
      exact .next (executes.mp step) (ih.mp tail)
    · intro run
      cases run with
      | next step tail => exact ⟨_,executes.mpr step,ih.mpr tail⟩

def scriptPlan (p : RelationOrder.Program) : Step :=
  (Flow.Series.compile enter p).bind fun _ => Flow.Series.compile command p

theorem planned :
    Flow.Runs machine (scriptPlan p) (initial (!strict)) () t ↔ RelationOrder.Runs (!strict) p t := by
  rw [scriptPlan,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,prep,body⟩
    cases declarations.mp prep
    exact statements.mp body
  · intro run
    exact ⟨(),_,declarations.mpr rfl,statements.mpr run⟩

theorem split :
    Flow.Runs machine (scriptPlan (p ++ q)) h () t ↔
    ∃ s, Flow.Runs machine (Flow.Series.compile command p) ((p ++ q).foldl hoist h) () s ∧
      Flow.Runs machine (Flow.Series.compile command q) s () t := by
  rw [scriptPlan,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,prep,body⟩
    cases declarations.mp prep
    exact Flow.Series.append.mp body
  · intro both
    exact ⟨(),_,declarations.mpr rfl,Flow.Series.append.mpr both⟩

end JsProof.JSCert.Registered.OperandOrder

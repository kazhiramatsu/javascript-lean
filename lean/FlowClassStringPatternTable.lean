import FlowClassStringPatternValues

/-! Evaluate the primitive entries in order and allocate exactly once.
    The older Allocated predicate specifies only the new array node.
    It permits unrelated effects absent from this execution. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternValues.ValueFlow
open Objects
open Flow.Linear (machine fetch effect sequence insist expectTrue Confirms)
open Values (Text Datum)
open StringScripts (World)
open StringScripts.StringFlow (V Code)
open StringPattern (Pattern)
open StringPattern.PatternFlow (call_exact request request_iff)
open RegExpMatch.AccessFlow (load load_effect reads)
open RegExpArray (guardAt)

def values : List Datum → Code Arrays.Slots
  | [] => .done []
  | d :: tail => (Flow.Plan.done (Objects.Value.primitive d)).bind fun v =>
    (values tail).bind fun rest => .done (some v :: rest)

theorem values_effect (xs h) :
    effect (values xs) h = some (elements xs,h) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    rw [values,sequence,effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,ih]
    rfl

def table (xs : List Datum) : Code Table :=
  (values xs).bind fun slots => fetch (Arrays.literal (some 1) slots) fun o =>
    (StringScripts.StringFlow.allocate o).bind fun i => .done ⟨i,xs.length⟩

theorem table_effect (xs h) :
    effect (table xs) h = literal h xs := by
  rw [table,sequence,values_effect,literal]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  cases Arrays.literal (some 1) (elements xs) <;> rfl

theorem table_iff {xs h a t} : Flow.Runs machine (table xs) h a t ↔ literal h xs = some (a,t) := by
  rw [Flow.Linear.runs_iff,table_effect]

theorem allocation {xs h a t} (ran : Flow.Runs machine (table xs) h a t) :
    Allocated h xs a t ∧ t.extra = h.extra := by
  have eq := table_iff.mp ran
  refine ⟨allocated eq,?_⟩
  obtain ⟨o,_,hit⟩ := Assign.bind_some_iff.mp eq
  cases hit
  rfl

theorem weaker (h : World) :
    ∃ a t, Allocated h [] a t ∧ t.extra.issued = h.extra.issued + 1 ∧
      ¬ Flow.Runs machine (table []) h a t := by
  let o := Arrays.build (some 1) 0 []
  let t := (h.allocate o).2
  let changed := {t with extra.issued := h.extra.issued + 1}
  have checked : literal h [] = some (⟨h.nodes.length,0⟩,t) := rfl
  have loose := allocated checked
  obtain ⟨obj,read,rest⟩ := loose.node
  refine ⟨_,changed,⟨loose.fresh,⟨obj,read,rest⟩,loose.count⟩,rfl,?_⟩
  intro ran
  exact Nat.succ_ne_self h.extra.issued (congrArg StringScripts.State.issued (allocation ran).2)

end JsProof.Test262.StringPatternValues.ValueFlow

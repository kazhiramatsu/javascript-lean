import ObjectIntlTrials
import ObjectAssignmentClose

/-!
BindingInitialization of a two-element Array literal through the
ordinary Array values iterator. After two successful next operations,
the pattern is full while [[Done]] is still false. Perform IteratorClose
at that point, without asking for a third next result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Choice
open Iteration
open Assignment.Closing (Hooks Closed close_iff)
open IteratorResult (doneKey valueKey)
open Loop (layout initial)

abbrev World := Indexed.World Unit
def first (sym : SymbolId) (a b : Value) : World :=
  Indexed.start (initial sym [a,b]) 8 .value

structure Taken (w : World) (x : Value) (j : ObjectId) (t : World) : Prop where
  step : Indexed.Step (Indexed.plain layout) w (j,t)
  live : Indexed.read t.heap j doneKey = some (.primitive (.flag false))
  bound : Indexed.read t.heap j valueKey = some x

def Pair (sym : SymbolId) (a b : Value) : Prop :=
  Trials.Input sym [a,b] ∧ ∃ i w j u,
    Taken (first sym a b) a i w ∧ Taken w b j u ∧
    u.cursor.source = some 8 ∧
    ∀ hooks : Hooks Unit, Closed hooks u.heap 12 (.normal ()) (.normal (),u.heap)

theorem take {w : World} {a b v : Value}
    (live : w.cursor.source = some 8) (kind : w.cursor.kind = .value)
    (node : w.heap.node 8 = some (Loop.array [a,b]))
    (bound : w.cursor.index < 2)
    (slot : (Loop.array [a,b]).own (Assign.indexKey w.cursor.index) = some (.fresh v)) :
    let u := Indexed.emit layout (Indexed.advance w w.cursor.index) v false
    Taken w v u.1 u.2 := by
  have size : Indexed.size w.heap 8 = some 2 :=
    Indexed.Literal.length node rfl (by decide)
  have len : (Indexed.plain layout).length w 8 = some (2,w) :=
    congrArg (fun x => x.map (fun i => (i,w))) size
  let t := Indexed.advance w w.cursor.index
  have data : (Indexed.plain layout).element t 8 w.cursor.index = some (v,t) :=
    congrArg (fun x => x.map (fun val => (val,t))) (Indexed.Literal.read_data node slot)
  have made := (Indexed.emitted layout t v false).2
  refine ⟨.emit (a:=8) live len (by decide) bound ?_,
    Indexed.Literal.read_data (w:=true) (c:=true) (e:=true) made.2.1 rfl,
    Indexed.Literal.read_data (w:=true) (c:=true) (e:=true) made.2.1 rfl⟩
  rw [kind]
  exact .value data

theorem pair (sym : SymbolId) (a b : Value) : Pair sym a b := by
  let step₁ := Indexed.emit layout (Indexed.advance (first sym a b) 0) a false
  let step₂ := Indexed.emit layout (Indexed.advance step₁.2 1) b false
  have small : ([a,b].map some).length ≤ Arrays.maxLength := by
    change 2 ≤ Arrays.maxLength; decide
  have start : (Loop.array [a,b]).own (Assign.indexKey 0) = some (.fresh a) := by
    unfold Loop.array ArrayCallback.Dense.buffer
    rw [Arrays.build_slot _ _ small (by decide)]
    rfl
  have second : (Loop.array [a,b]).own (Assign.indexKey 1) = some (.fresh b) := by
    unfold Loop.array ArrayCallback.Dense.buffer
    rw [Arrays.build_slot _ _ small (by decide)]
    rfl
  refine ⟨Trials.materialized _ _ (by change 2 ≤ Arrays.maxLength; decide),step₁.1,step₁.2,step₂.1,step₂.2,
    take (a:=a) (b:=b) rfl rfl rfl (Nat.zero_lt_succ _) start,
    take (a:=a) (b:=b) rfl rfl rfl (Nat.lt_succ_self _) second,rfl,fun hooks => ?_⟩
  apply close_iff.mp
  rfl

end JsProof.Objects.Intl.Options.Choice

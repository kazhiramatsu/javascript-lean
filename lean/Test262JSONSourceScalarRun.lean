import Test262JSONContext

/-! Scalar root certificates retain the exact matched source, with
whitespace outside the matched token excluded. The trace is unique
for every extension of the unused child table. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONSourceScalar
open Objects
open Values (Text Datum)
open JSONContext (Sources wanted world)
open ModuleJSON.Data (initial)

structure Query where
  input : Text
  sources : Sources
  expected : JSONDirect.Literal
  deriving Repr, Lean.ToExpr

abbrev Program := List Query

def initialHeap := JSONReviver.initial initial 0

def Returned (sources : Sources) (node : JSONSlice.Node) :=
  ∀ table, Reviver.Starts (world sources initial) 64
    (.es2026 table (some node.record)) 0 initialHeap node.value
    (.normal node.value,⟨initial.nodes ++ [Reviver.root 0 node.value],1⟩)

theorem returned {sources : Sources} {node : JSONSlice.Node} {d : Datum}
    (value : node.value = .primitive d) (same : wanted sources 0 = some node.source) :
    Returned sources node := by
  intro table
  apply Reviver.start_iff.mp
  let wrapped := Reviver.root 0 node.value
  let h := (initialHeap.allocate wrapped).2
  have nodeAt : h.node initial.nodes.length = some wrapped := Heap.node_allocate initialHeap _
  have got : Get JSONReviver.noGetters h initial.nodes.length (.string [])
      (.object initial.nodes.length) h.nodes.length (.normal node.value,h) :=
    ⟨_,.own nodeAt (Object.own_put _ _ _),.data⟩
  let edition := Reviver.Edition.es2026 table (some node.record)
  have ctx : edition.context node.value = some ⟨some node.source⟩ := by
    rw [value]
    exact Reviver.original_primitive table node.record d value
  rw [Reviver.start]
  change Reviver.run (world sources initial) 64 edition h initial.nodes.length [] = _
  rw [Reviver.run]
  change Reviver.thenDo (Objects.get JSONReviver.noGetters h initial.nodes.length
    (.string []) (.object initial.nodes.length) h.nodes.length) _ = _
  rw [Objects.get_iff.mp got]
  dsimp only [Reviver.thenDo,Option.bind,Outcome.bind]
  rw [ctx]
  have noneBelow : Reviver.descend (world sources initial)
      (Reviver.run (world sources initial) 63) edition node.value h = some (.normal (),h) := by
    rw [value]
    rfl
  rw [noneBelow]
  change JSONContext.call sources h node.value (some ⟨some node.source⟩) = _
  rw [JSONContext.call,ite_eq_left (show some node.source = wanted sources h.extra ∧
      h.extra < 9007199254740991 from ⟨same.symm,show 0 < 9007199254740991 by decide⟩)]
  rfl

def accepts (q : Query) : Bool :=
  decide (JSONGrammar.valid q.input = some true) &&
    (JSONSlice.scalar q.input).any fun pair =>
      decide (JSONGrammar.trim pair.2 = []) &&
      decide (wanted q.sources 0 = some pair.1.source) &&
      q.expected.eval.any fun d => decide (pair.1.value = .primitive d)

def Correct (q : Query) :=
  ∃ node tail d, JSONSlice.Atom q.input node tail ∧ JSONGrammar.trim tail = [] ∧
    JSONGrammar.Parsed q.input (.normal node.value initial) ∧
    q.expected.eval = some d ∧ node.value = .primitive d ∧
    wanted q.sources 0 = some node.source ∧ Returned q.sources node ∧
    JSONContext.Checked q.sources initial

theorem correct {q} (ok : accepts q = true) : Correct q := by
  obtain ⟨valid,ok⟩ := Bool.and_eq_true_iff.mp ok
  cases part : JSONSlice.scalar q.input with
  | none => rw [part] at ok; cases ok
  | some result =>
    obtain ⟨node,tail⟩ := result
    rw [part] at ok
    obtain ⟨spelling,lit⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨done,source⟩ := Bool.and_eq_true_iff.mp spelling
    cases want : q.expected.eval with
    | none => rw [want] at lit; cases lit
    | some d =>
      rw [want] at lit
      have exactValue : node.value = .primitive d := of_decide_eq_true lit
      have exactSource : wanted q.sources 0 = some node.source := of_decide_eq_true source
      have complete : JSONGrammar.trim tail = [] := of_decide_eq_true done
      have atom := JSONSlice.consumed part
      have parse := JSONSlice.root atom complete (JSONGrammar.syntax_valid (of_decide_eq_true valid))
      exact ⟨node,tail,d,atom,complete,parse.1,want,exactValue,exactSource,
        returned exactValue exactSource,JSONContext.checked _ _⟩

def check (p : Program) := p.all accepts
def Verified (p : Program) := ∀ q ∈ p, Correct q

theorem verified {p} (ok : check p = true) : Verified p :=
  fun _ mem => correct ((Values.checked_all _ _).mp ok _ mem)

end JsProof.Test262.JSONSourceScalar

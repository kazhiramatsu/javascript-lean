import Test262JSONRawRoundTripCall

/-! Connect the primitive parse record to an allocated reviver
context and to the returned value. Changing the unused child table
cannot change the source of this scalar. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONRawRoundTrip
open Objects
open Objects.Assign (bind_some_iff)
open GeneratorMeta (V Store)
open ModuleJSON.Data (initial)
open Values (Text Number Datum)

def before (v : V) := (initial.allocate (Reviver.root 0 v)).2

def runSource (node : JSONSlice.Node) (records : Reviver.Records) :=
  Reviver.start world 1 (.es2026 records (some node.record)) 0 initial node.value

theorem scalar_call {node : JSONSlice.Node} {d : Datum} (value : node.value = .primitive d)
    (table : Reviver.Records) :
    runSource node table =
      (restore node.source node.value).map
        (fun w => (.normal w,contextHeap (before node.value) node.source)) := by
  let wrapped := Reviver.root 0 node.value
  let h := (initial.allocate wrapped).2
  have nodeAt : h.node initial.nodes.length = some wrapped := Heap.node_allocate initial _
  have got : Get JSONReviver.noGetters h initial.nodes.length (.string [])
      (.object initial.nodes.length) h.nodes.length (.normal node.value,h) :=
    ⟨_,.own nodeAt (Object.own_put _ _ _),.data⟩
  let edition := Reviver.Edition.es2026 table (some node.record)
  have ctx : edition.context node.value = some ⟨some node.source⟩ := by
    rw [value]
    exact Reviver.original_primitive table node.record d value
  rw [runSource,Reviver.start]
  change Reviver.run world 1 edition h initial.nodes.length [] = _
  rw [Reviver.run]
  change Reviver.thenDo (Objects.get JSONReviver.noGetters h initial.nodes.length
    (.string []) (.object initial.nodes.length) h.nodes.length) _ = _
  rw [Objects.get_iff.mp got]
  dsimp only [Reviver.thenDo,Option.bind,Outcome.bind]
  rw [ctx]
  have noneBelow : Reviver.descend world (Reviver.run world 0) edition node.value h =
      some (.normal (),h) := by
    rw [value]
    rfl
  rw [noneBelow]
  exact visit_source h node.source node.value

def readBack (xs : Text) : Option (Number × Int) := do
  guard (decide (JSONGrammar.valid xs = some true))
  let (node,[]) ← JSONSlice.scalar xs | none
  guard (decide (node.source = xs))
  let .primitive (.number n) := node.value | none
  let (.normal (.primitive (.big z)),_) ← runSource node (fun _ => none) | none
  return (n,z)

def Recovered (xs : Text) (n : Number) (z : Int) :=
  ∃ node : JSONSlice.Node, node.source = xs ∧ node.value = .primitive (.number n) ∧
    JSONSlice.Atom xs node [] ∧ JSONGrammar.Parsed xs (.normal node.value initial) ∧
    BigIntConversion.Called (.primitive (.text xs)) (.value z) ∧
    (∃ rem, Compound.ArithmeticNumber.remainder n (Number.ofNat 1) = some rem ∧
      rem.strictEqual (Number.ofNat 0) = true) ∧
    ∀ records, Reviver.Starts world 1 (.es2026 records (some node.record)) 0 initial
      node.value (.normal (.primitive (.big z)),contextHeap (before node.value) xs)

theorem finished {node : JSONSlice.Node} {n z h}
    (value : node.value = .primitive (.number n))
    (ok : runSource node (fun _ => none) = some (.normal (.primitive (.big z)),h)) :
    restore node.source node.value = some (.primitive (.big z)) := by
  rw [scalar_call value] at ok
  cases result : restore node.source node.value with
  | none => rw [result] at ok;cases ok
  | some v => rw [result] at ok;cases ok;rfl

theorem recovered {xs n z} (ok : readBack xs = some (n,z)) : Recovered xs n z := by
  unfold readBack at ok
  obtain ⟨_,valid,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨node,tail⟩,atom,ok⟩ := bind_some_iff.mp ok
  cases tail with
  | cons => cases ok
  | nil =>
    obtain ⟨_,spelling,ok⟩ := bind_some_iff.mp ok
    have same := of_decide_eq_true (ModuleJSON.acceptedGuard spelling)
    have grammar := JSONGrammar.syntax_valid (of_decide_eq_true (ModuleJSON.acceptedGuard valid))
    have scanned := JSONSlice.consumed atom
    have parsed := (JSONSlice.root scanned rfl grammar).1
    cases v : node.value with
    | primitive d =>
      rw [v] at ok
      cases d with
      | number num =>
        obtain ⟨⟨result,h⟩,ran,last⟩ := bind_some_iff.mp ok
        cases result with
        | normal y =>
          cases y with
          | primitive d =>
            cases d with
            | big answer =>
              cases last
              have done := finished v ran
              have numeric := done
              rw [v,same] at numeric
              obtain ⟨condition,cast⟩ := restored numeric
              refine ⟨node,same,v,scanned,parsed,cast,condition,?_⟩
              intro records
              apply Reviver.start_iff.mp
              change runSource node records = _
              rw [scalar_call v,done,same]
              rfl
            | _ => cases last
          | _ => cases last
        | _ => cases last
      | _ => cases ok
    | _ => rw [v] at ok;cases ok

end JsProof.Test262.JSONRawRoundTrip

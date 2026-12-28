import Test262ArrayBarrierGet

/-!
Getter effects enter the actual ArrayCallback probe. Map and filter
allocate via the original Array species and define their own outputs.
A marker callback takes the ordinary global binding write path.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBarrier
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open IteratorCells (plain literal)
open ArrayCallback (Event)
open Properties (Fields)

def base (g : Getters) (strict : Bool) : ArraySearch.Ops Phase :=
  ArraySearch.ordinary (call g strict) (fun _ _ => none) fun h v =>
    match v with
    | .primitive (.number x) => some (.normal (ArraySearch.truncate x),h)
    | _ => none

def species (g : Getters) (strict : Bool) : ArraySpecies.Ops Phase where
  current := 0
  isArray h i := if i = source then some (.normal true,h) else none
  get h i k :=
    let property := if k = ArraySpecies.speciesKey then IteratorCells.speciesKey else k
    Objects.get (call g strict) h i property (.object i) h.nodes.length
  kind _ i := if i = arrayCtor then .array 0 else .other
  fresh h n := ArrayFrom.arrayTarget arrayProto h (some n)
  construct h i n := if i = arrayCtor then ArrayFrom.arrayTarget arrayProto h (some n) else none

def test (idx val : V) : Option (Nat × Datum) → Bool
  | none => true
  | some (i,d) => GeneratorMeta.strict idx (num i) && GeneratorMeta.strict val (.primitive d)

def write (g : Getters) (h : Memory) (b : Bool) : Option Reply := do
  let (.normal true,t) ← Objects.set (call g false) h global resultKey (flag b)
    (.object global) h.nodes.length | none
  return (.normal .undef,t)

def answer (g : Getters) (h : Memory) (yes : Bool) : Response → Option Reply
  | .constant b => some (.normal (flag b),h)
  | .branch b c => some (.normal (flag (if yes then b else c)),h)
  | .mark _ b => if yes then write g h b else some (.normal .undef,h)

def callback (p : Program) (h : Memory) (fn : Invocation) : Option Reply := do
  guard (decide (fn.callback = .object mapFn))
  let args := if p.cb.folds then fn.args.tail else fn.args
  let [v,idx,.object i] := args | none
  guard (decide (i = source))
  answer p.defs h (test idx v p.cb.inspect) p.cb.response

def ops (p : Program) (strict : Bool) : ArrayCallback.Ops Phase where
  base := base p.defs strict
  callable _ fn := decide (fn = .object mapFn)
  invoke := callback p
  allocate := ArraySpecies.create (species p.defs strict)
  create := ArrayFrom.arrayDefine

def request (p : Program) : ArrayCallback.Request :=
  ⟨p.method,.object source,.object mapFn,p.seed.map Value.primitive⟩

def evaluate (p : Program) (strict : Bool) (h : Memory) :=
  ArrayCallback.run (ops p strict) h (request p) p.input.length

variable {p : Program} {h : Memory} {tr : Trail Phase} {strict : Bool}

theorem write_result {g b t} (ok : write g h b = some t) :
    Set (call g false) h global resultKey (flag b) (.object global) h.nodes.length
      (.normal true,t.2) ∧ t.1 = .normal .undef := by
  obtain ⟨⟨result,_⟩,setOk,done⟩ := unpack ok
  cases result with
  | normal v =>
    cases v <;> cases done
    exact ⟨set_iff.mpr setOk,rfl⟩
  | _ => cases done

theorem evaluate_iff :
    evaluate p strict h = some tr ↔ ArrayCallback.Executes (ops p strict) h (request p) tr ∧
      tr.events.length ≤ p.input.length := ArrayCallback.run_iff

theorem event_callback {ev fn} (ok : evaluate p strict h = some tr)
    (mem : ev ∈ tr.events) (called : ev.call = some fn) :
    ∃ prior result, callback p prior fn = some result := by
  cases (evaluate_iff.mp ok).1 with
  | typeError | thrown => cases mem
  | ready prep visits =>
    obtain ⟨prior,result,ran⟩ := visits.called mem called
    rw [(BranchScripts.same_request prep).1] at ran
    exact ⟨_,_,ran⟩

theorem allocated {i n out} (ok : (ops p strict).allocate h i n = some out) :
    ArraySpecies.Creates (species p.defs strict) h i n out :=
  ArraySpecies.create_iff.mp ok
end JsProof.Test262.ArrayBarrier

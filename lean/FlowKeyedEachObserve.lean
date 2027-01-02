import FlowKeyedEachInvoke

/-!
Read counters, array elements and optional record fields before
evaluating the expected expression. A caught exception allows the next
command to inspect the callback's complete post-state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedEachComposition
open Values Objects Flow.Linear KeyedEach
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry)
open KeyedGate (Trace)
variable {s t : KeyedEach.State} {h u : World} {x : String} {i : ObjectId} {v : V}
  {site : Site} {f : KeyedEach.Frame} {e : Entry} {err : Option Fault}
  {c : Call} {r : KeyedEach.History} {cmd : Command} {strict : Bool}
  {xs ys : List Command} {p : KeyedEach.Program}


def get (s : KeyedEach.State) (x : String) (k : Key) : Query.Op V :=
  fetch (KeyedTable.bound s.store x) fun i => fetch (ObjectBox.read s.heap i k) .done

theorem get_eq (s : KeyedEach.State) (x : String) (k : Key) :
    Query.eval (get s x k) = KeyedEach.get s x k := by
  rw [get,Query.lookup,KeyedEach.get]
  apply continue_eq;intro _;exact Query.read _

def actual (s : KeyedEach.State) : Actual → Query.Op V
  | .counter x => fetch (s.count x) fun n => .done (.primitive (.number (.ofNat n)))
  | .length x => get s x Assign.lengthKey
  | .property x prop => get s x (key prop)
  | .indexed x i prop => (get s x (Assign.indexKey i)).bind fun v =>
    fetch (field s.heap v prop) .done

theorem actual_eq (s : KeyedEach.State) (a : Actual) :
    Query.eval (actual s a) = KeyedEach.actual s a := by
  cases a with
  | counter => rw [actual,Query.lookup,KeyedEach.actual];rfl
  | indexed =>
    rw [actual,Query.bind,get_eq,KeyedEach.actual]
    apply continue_eq;intro _;exact Query.read _
  | _ => exact get_eq ..

def expectedOuter : Expected → Plan V
  | .leaf x => data.lift id (KeyedTableComposition.atom x)
  | .outer x => .read fun s => fetch (s.get x) .done
  | .scriptThis => .done (.object global)

theorem expectedOuter_eq (s : KeyedEach.State) (input : Expected) :
    effect (expectedOuter input) s = KeyedEach.expectedOuter s input := by
  cases input with
  | leaf x =>
    rw [expectedOuter,lift_eq,KeyedTableComposition.atom_eq,KeyedEach.expectedOuter]
    dsimp only [data,projection]
    cases KeyedTable.value s.store x <;> rfl
  | outer => rw [expectedOuter,effect,JsProof.Flow.Linear.lookup,KeyedEach.expectedOuter];rfl
  | scriptThis => rfl

def observe (a : Actual) (e : Expected) : Plan Unit :=
  .read fun s =>
  (isolate () (actual s a)).bind fun result =>
  (expectedOuter e).bind fun v => insist (decide (result.1 = v)) (.done ())

theorem observe_eq (s : KeyedEach.State) (a : Actual) (e : Expected) :
    store (observe a e) s = KeyedEach.observe s a e := by
  rw [observe,store_read,store_bind,isolate_eq,Query.result,actual_eq,KeyedEach.observe]
  cases KeyedEach.actual s a with
  | none => rfl
  | some v =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    apply store_on (expectedOuter_eq ..)
    intro w t;dsimp only;rw [store_test];rfl

theorem observe_iff {a : Actual} {expected : Expected} :
    Trace (observe a expected) s () t ↔ Observed s a expected t := by
  rw [Trace,store_trace,observe_eq,KeyedEach.observe_iff]

def check (result : Result) : Check → Plan Unit
  | .normal | .undef => insist result.2.isNone (.done ())
  | .result b => insist result.2.isNone (assign b "result" .undef)
  | .raises e => JsProof.Flow.Linear.require (result.2 = some e) (.done ())

theorem check_eq (r : KeyedEach.History) (ch : Check) :
    store (check (r.log,r.error) ch) r.state = KeyedEach.check r ch := by
  cases ch with
  | normal | undef => rw [check,insist,KeyedEach.check];dsimp only;split <;> rfl
  | result b =>
    rw [check,insist,KeyedEach.check]
    dsimp only
    split
    · exact assign_eq ..
    · rfl
  | raises e =>
    rw [check,JsProof.Flow.Linear.require,KeyedEach.check]
    dsimp only
    split <;> rfl

theorem outcome_iff {ch : Check} :
    Trace (check (r.log,r.error) ch) r.state () t ↔ Checked r t ch := by
  rw [Trace,store_trace,check_eq,KeyedEach.check_iff]

end JsProof.Test262.KeyedEachComposition

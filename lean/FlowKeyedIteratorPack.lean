import FlowKeyedIteratorCreate

/-!
Map entry iteration allocates a fresh key-value pair before the result
record. An exhausted iterator allocates the record with done set to true
without constructing a payload.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedIteratorComposition
open Values Objects Flow.Linear KeyedIterator
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry Scan)
open KeyedGate (Trace)
variable {s t : KeyedIterator.State} {h u : KeyedTable.State} {x coll : String}
  {i : ObjectId} {v : V} {view w : View} {it : KeyedIterator.Iterator}
  {scan : Scan} {table : Keyed.Table} {dest : Dest} {cmd : Command} {strict : Bool}
  {xs ys : List Command} {p : KeyedIterator.Program}


abbrev Inner := KeyedTableComposition.Plan

def value (it : KeyedIterator.Iterator) (e : Entry) : Inner V :=
  match it.view with
  | .keys => .done e.key
  | .values => .done e.value
  | .entries => KeyedTableComposition.literalArray [e.key,e.value]

theorem value_eq (it : KeyedIterator.Iterator) (e : Entry) (h : KeyedTable.State) :
    effect (value it e) h = payload h it e := by
  unfold value payload
  cases it.view with
  | keys | values => rfl
  | entries => exact KeyedTableComposition.literal_eq ..

def resultPlan (v : V) (done : Bool) : Inner V :=
  KeyedTableComposition.allocateObject (resultObject v done)

theorem result_eq (v : V) (done : Bool) (h : KeyedTable.State) :
    effect (resultPlan v done) h = some (result h v done) :=
  KeyedTableComposition.allocate_eq ..

def packet (it : KeyedIterator.Iterator) : Scan → Inner V
  | .done => resultPlan .undef true
  | .yield e _ => (value it e).bind fun v => resultPlan v false

theorem packet_eq (it : KeyedIterator.Iterator) (scan : Scan) (h : KeyedTable.State) :
    effect (packet it scan) h = pack h it scan := by
  cases scan with
  | done => exact result_eq ..
  | yield e _ =>
    rw [packet,Flow.Linear.sequence,value_eq,pack]
    apply continue_eq;rintro ⟨v,t⟩;exact result_eq ..

theorem packet_iff : Trace (packet it scan) h v u ↔ Packed h it v u scan := by
  rw [Trace,trace_iff,packet_eq,pack_iff]

def bindResult (v : V) : Dest → Inner Unit
  | none => .done ()
  | some (b,x) => .read fun h =>
    insist (KeyedTable.writable h b x) (.write (KeyedTable.assign h b x v) (.done ()))

theorem bind_eq (v : V) (dest : Dest) (h : KeyedTable.State) :
    store (bindResult v dest) h = binding h v dest := by
  cases dest with
  | none => rfl
  | some target =>
    cases target
    rw [bindResult,store_read,store_test,binding];rfl

def complete (it : KeyedIterator.Iterator) (scan : Scan) (dest : Dest) : Inner Unit :=
  (packet it scan).bind fun v => bindResult v dest

theorem complete_eq (it : KeyedIterator.Iterator) (scan : Scan) (dest : Dest)
    (h : KeyedTable.State) :
    store (complete it scan dest) h = (pack h it scan >>= fun (v,u) => binding u v dest) := by
  unfold complete
  apply store_on (packet_eq ..);intro v u;exact bind_eq ..

end JsProof.Test262.KeyedIteratorComposition

import FlowTemporalMonthLiteral

/-!
Object.entries inspects the live holder on the current heap through the
ordinary enumeration operation. The old relation fixes the resulting heap
and leaves fresh time slots and the symbol counter unspecified. The VM
preserves the counter, retains every existing slot, and leaves newly
allocated enumeration arrays unbranded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalMonth
open GeneratorMeta (V key str ascii)
open ArrayCallback (indexValue)
open TopLevel (Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : TemporalMonth.Realm} {p : TemporalMonth.Program}
  {strict era : Bool} {sys : Machine S} {row : Row} {i j k n m y a b tab : Nat}
  {ref : Option ObjectId} {e f d : Env} {o : Object} {x v : V}
variable {call : Calls S} {global : Object}
open Assign (indexKey)
variable {right left : V}
variable {tables : Tables}


def adopt (w : World S) (h : Heap S) : World S :=
  ⟨h,fun i => if i < w.heap.nodes.length then w.internal i else none,w.symbol⟩

theorem adopted (growth : w.extendsHeap t) : w.extendsHeap (adopt w t.heap) := by
  refine ⟨growth.1,?_⟩
  intro i o node
  exact ⟨(growth.2 _ _ node).1,ite_eq_left (Heap.node_lt node)⟩

theorem entries_adopt {x y : ObjectId} (steps : Entries r p w i a b j x y t) :
    Entries r p w i a b j x y (adopt w t.heap) :=
  ⟨steps.1,steps.2.1,steps.2.2.1,steps.2.2.2.1,steps.2.2.2.2.1,adopted steps.2.2.2.2.2⟩

def enumerate (r : TemporalMonth.Realm) (call : Calls S) (i : ObjectId) : Code S ObjectId :=
  seq (checkAt 1 r.objectCtor (key "entries") (.object r.entries)) <|
    .action (fun w => do
      let answer ← Enumerate.run (Enumerate.ordinary (factory r) call Assign.noBox)
        w.heap (.enumerable .entries) (.object i)
      let .normal j := answer.result | none
      return (j,adopt w answer.heap)) "month table enumeration failed"

theorem enumerate_run {x y : ObjectId} (steps : Entries r p w i a b j x y t) (call : Calls S) :
    Trace (enumerate r call i) w j (adopt w t.heap) := by
  rw [enumerate,trace_iff,seq_iff]
  refine ⟨w,checkAt_iff.mpr ⟨steps.1,rfl⟩,?_⟩
  rw [Flow.Runs.action_iff,Enumerate.run_iff.mpr (steps.2.1 call)]
  rfl

def entries (r : TemporalMonth.Realm) (p : TemporalMonth.Program) (call : Calls S) : Code S Tables :=
  (literal r p).bind fun data =>
    (enumerate r call data.1).bind fun i =>
      .done ⟨i,data.1,some data.2.1,some data.2.2⟩

theorem entries_run (live : Live r p w) (ok : Bounds p) (src : p.source = .entries) :
    ∃ tables left right t, PreparedTable r p w tables left right t ∧
      ∀ call, Trace (entries r p call) w tables t := by
  let i := w.heap.nodes.length
  let a := i+1
  let b := i+2
  let u := Rows (w.push (table r p a b) none) r p
  obtain ⟨lit,ext,data,x,y⟩ := TemporalMonth.literal r ok w
  obtain ⟨j,f,g,z,steps⟩ := TemporalMonth.entries (live.keep ext) ok data
  obtain ⟨_,_,first,second,outer,after⟩ := entries_adopt steps
  refine ⟨⟨j,i,some a,some b⟩,_,_,adopt u z.heap,⟨.entries src lit (entries_adopt steps),outer,
    .entry src rfl first (.entry src (after.2 _ _ x).1),
    .entry src rfl second (.entry src (after.2 _ _ y).1),World.append ext after⟩,?_⟩
  intro call
  exact bind_iff.mpr ⟨(i,a,b),u,literal_run r ok w,bind_iff.mpr
    ⟨j,_,enumerate_run steps call,trace_iff.mpr .done⟩⟩

def setup (r : TemporalMonth.Realm) (p : TemporalMonth.Program) (call : Calls S) : Code S Tables :=
  match p.source with
  | .entries => entries r p call
  | .computed => computed r p call
  | .condition .. => simple r p

theorem setup_run (live : Live r p w) (ok : Bounds p) :
    ∃ tables left right t, PreparedTable r p w tables left right t ∧
      ∀ call, Trace (setup r p call) w tables t := by
  unfold setup
  cases src : p.source with
  | entries => exact entries_run live ok src
  | computed => exact computed_run live ok src
  | condition =>
    obtain ⟨data,a,b,t,run,actual⟩ := simple_run w r src
    exact ⟨data,a,b,t,actual,fun _ => run⟩

end JsProof.Test262.TemporalMonthComposition

import FlowTemporalMonthLayout

/-!
Computed-key scripts allocate both arrays before their holder, then
perform two ordinary assignments. A setter or a failed Set would be
visible in this plan. The returned table address is precisely the one
used by each subsequent expected-value read.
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


def addRow (r : TemporalMonth.Realm) (row : Row) : Code S ObjectId :=
  .action (fun w => do
    let (i,h) ← Enumerate.create (factory r) w.heap (row.cells.map indexValue)
    return (i,{w.push (cells r row) none with heap := h})) "row allocation failed"

theorem add_run (w : World S) (r : TemporalMonth.Realm) (fits : row.fits) :
    Trace (addRow r row) w w.heap.nodes.length (w.push (cells r row) none) := by
  rw [addRow,trace_iff,Flow.Runs.action_iff,array r w fits]
  rfl

def put (call : Calls S) (i : ObjectId) (k : Key) (v : V) : Code S Unit :=
  .action (fun w => do
    let (.normal true,h) ← Objects.set call w.heap i k v (.object i) 2 | none
    return ((),{w with heap := h})) "computed month table write failed"

theorem put_run {k : Key} (hit : Writes w o k v) (call : Calls S) :
    Trace (put call w.heap.nodes.length k v) (w.push o none) ()
      (w.push (o.put k (.fresh v)) none) := by
  rw [put,trace_iff,Flow.Runs.action_iff,hit call]
  rfl

def computed (r : TemporalMonth.Realm) (p : TemporalMonth.Program)
    (call : Calls S) : Code S Tables :=
  (addRow r p.a).bind fun a =>
    (addRow r p.b).bind fun b =>
      (TemporalWorld.allocate (empty r)).bind fun tab =>
        seq (put call tab (indexKey p.a.year) (.object a)) <|
          seq (put call tab (indexKey p.b.year) (.object b)) <|
            (numbers r p).bind fun i => .done ⟨i,tab,some a,some b⟩

theorem computed_run (live : Live r p w) (ok : Bounds p)
    (src : p.source = .computed) :
    ∃ tables left right t, PreparedTable r p w tables left right t ∧
      ∀ call, Trace (computed r p call) w tables t := by
  let a := w.heap.nodes.length
  let b := a+1
  let u := w.push (cells r p.a) none
  let v := Rows w r p
  let o := table r p a b
  let tab := v.heap.nodes.length
  let z := v.push o none
  obtain ⟨growth,left,right⟩ := rows w r p
  have leftStep := add_run w r ok.2.2.1.1
  have rightStep := add_run u r ok.2.2.2.1
  have defB := array r u ok.2.2.2.1
  rw [show u.heap.nodes.length = b from count w _] at defB rightStep
  have writes := TemporalMonth.computed (live.keep growth) ok a b
  obtain ⟨i,t,numStep,nums,arr,g⟩ := numbers_run z r p
  have more := World.append (v.push_preserves o none) g
  have hit : t.heap.node tab = some o := (g.2 _ _ (v.heap.node_allocate o)).1
  have keys := layout r a b ok
  have flag : p.source.stringYear = false := by rw [src];rfl
  refine ⟨⟨i,tab,some a,some b⟩,_,_,t,⟨.computed (u:=u) (v:=v) src
    (array r w ok.2.2.1.1) defB writes.1 writes.2 nums,arr,
      .number flag (.computed src hit keys.left (more.2 _ _ left).1)
        (fun _ => ⟨a,o,rfl,hit,keys.left⟩),
      .number flag (.computed src hit keys.right (more.2 _ _ right).1)
        (fun _ => ⟨b,o,rfl,hit,keys.right⟩),World.append growth more⟩,?_⟩
  intro call
  refine bind_iff.mpr ⟨a,u,leftStep,bind_iff.mpr ⟨b,v,rightStep,bind_iff.mpr
    ⟨tab,v.push (empty r) none,trace_iff.mpr (TemporalWorld.allocate_iff.mpr ⟨rfl,rfl⟩),?_⟩⟩⟩
  exact trace_iff.mpr (seq_iff.mpr ⟨_,trace_iff.mp (put_run writes.1 call),
    seq_iff.mpr ⟨_,trace_iff.mp (put_run writes.2 call),
      Flow.Runs.bind_iff.mpr ⟨i,t,trace_iff.mp numStep,.done⟩⟩⟩)

end JsProof.Test262.TemporalMonthComposition

import FlowTemporalMonthLoop

/-!
Retain concrete object identities in addition to the legacy Ready
witness. The computed script keeps both arrays in the calculated-key
table. The entries script supplies two nested pairs. A conditional
expression needs neither a table nor a cell array.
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


structure Tables where
  outer : ObjectId
  base : ObjectId
  first : Option ObjectId
  second : Option ObjectId

variable {tables : Tables}

inductive RowAt (r : TemporalMonth.Realm) (p : TemporalMonth.Program) (row : Row)
    (tab : ObjectId) (ref : Option ObjectId) (w : World S) : V → Prop where
  | entry {i j : ObjectId} : p.source = .entries → ref = some j →
      Pair r w i (yearText row.year) (.object j) → Bound r p row w (some j) →
      RowAt r p row tab ref w (.object i)
  | number : p.source.stringYear = false → Bound r p row w ref → Link p row tab ref w →
      RowAt r p row tab ref w (indexValue row.year)

theorem row_kept (atRow : RowAt r p row tab ref w x) (ext : w.extendsHeap t) :
    RowAt r p row tab ref t x := by
  cases atRow with
  | entry src eq pair bound => exact .entry src eq (pair.keep ext) (bound.keep ext)
  | number src bound link => exact .number src (bound.keep ext) (keep link ext)

theorem row_argument (atRow : RowAt r p row tab ref w x) : Argument r p row w x := by
  cases atRow with
  | entry src _ pair bound => exact .entries src pair bound
  | number src bound _ => exact .number src bound

structure PreparedTable (r : TemporalMonth.Realm) (p : TemporalMonth.Program)
    (w : World S) (tables : Tables) (left right : V) (t : World S) : Prop where
  setup : Setup r p w tables.outer t
  pair : Pair r t tables.outer left right
  a : RowAt r p p.a tables.base tables.first t left
  b : RowAt r p p.b tables.base tables.second t right
  growth : w.extendsHeap t

theorem prepared (h : PreparedTable r p w tables left right t) :
    Ready r p w tables.outer left right t :=
  ⟨h.setup,h.pair,row_argument h.a,row_argument h.b,h.growth⟩

def numbers (r : TemporalMonth.Realm) (p : TemporalMonth.Program) : Code S ObjectId :=
  TemporalWorld.allocate (pair r (indexValue p.a.year) (indexValue p.b.year))

theorem numbers_run (w : World S) (r : TemporalMonth.Realm) (p : TemporalMonth.Program) :
    ∃ i t, Trace (numbers r p) w i t ∧ Numbers r p w i t ∧
      Pair r t i (indexValue p.a.year) (indexValue p.b.year) ∧ w.extendsHeap t := by
  let o := pair r (indexValue p.a.year) (indexValue p.b.year)
  exact ⟨w.heap.nodes.length,w.push o none,
    trace_iff.mpr (TemporalWorld.allocate_iff.mpr ⟨rfl,rfl⟩),rfl,
    w.heap.node_allocate o,w.push_preserves o none⟩

def simple (r : TemporalMonth.Realm) (p : TemporalMonth.Program) : Code S Tables :=
  (numbers r p).bind fun i => .done ⟨i,i,none,none⟩

theorem simple_run {d a b c : Nat} (w : World S) (r : TemporalMonth.Realm)
    (src : p.source = .condition d a b c) :
    ∃ tables left right t, Trace (simple r p) w tables t ∧ PreparedTable r p w tables left right t := by
  obtain ⟨i,t,run,nums,arr,growth⟩ := numbers_run w r p
  have flag : p.source.stringYear = false := by rw [src];rfl
  have missing (row : Row) : Link p row i none t := by
    intro bad
    rw [src] at bad
    contradiction
  exact ⟨⟨i,i,none,none⟩,_,_,t,bind_iff.mpr ⟨i,t,run,trace_iff.mpr .done⟩,
    .simple src nums,arr,.number flag (.choice src) (missing _),
      .number flag (.choice src) (missing _),growth⟩

end JsProof.Test262.TemporalMonthComposition

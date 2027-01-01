import FlowTemporalYearBody
import FlowCounterCompose

/-!
Build the optional options object and the single year table. Each
constant is declared and initialized using the Script environment.
The reference used by includes is precisely the table's fresh identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalYearComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalWorld
open TemporalYear
open GeneratorMeta (key str V ascii)
open Flow (Runs)
open TopLevel (Env)
variable {S : Type} {sys : Machine S} {w t u : World S} {o : Object}
  {p : TemporalYear.Program} {r : TemporalYear.Realm} {strict era : Bool}
  {ref : Option ObjectId} {y i j n : Nat} {a b : CalendarYear.Answer}
  {e f : Env}

def init (r : TemporalYear.Realm) (p : TemporalYear.Program) : Code S Unit :=
  if p.calendar.compact then .done ()
  else .read fun w => .write (w.push (options r) none) (.done ())

theorem init_iff : Trace (init r p) w () t ↔ initialization r p w = t := by
  rw [trace_iff,init,initialization]
  split
  · rw [Runs.done_iff,and_iff_right rfl]
  · rw [Runs.read_iff,Runs.write_iff,Runs.done_iff,and_iff_right rfl]

def table (r : TemporalYear.Realm) : Option (List Nat) → Code S (Option ObjectId)
  | none => .done none
  | some xs => .read fun w =>
    .write (w.push (array r xs) none) (.done (some w.heap.nodes.length))

theorem table_iff {ys : Option (List Nat)} : Trace (table r ys) w ref t ↔
    Allocate r w ys ref t := by
  rw [trace_iff]
  cases ys with
  | none =>
    rw [table,Runs.done_iff]
    exact ⟨fun ⟨x,y⟩ => by cases x; cases y; exact .skip,fun ok => by cases ok; exact ⟨rfl,rfl⟩⟩
  | some xs =>
    rw [table,Runs.read_iff,Runs.write_iff,Runs.done_iff]
    exact ⟨fun ⟨x,y⟩ => by cases x; cases y; exact .table xs,
      fun ok => by cases ok; exact ⟨rfl,rfl⟩⟩

def prepareHeap (r : TemporalYear.Realm) (p : TemporalYear.Program) :
    Code S (Option ObjectId) := seq (init r p) (table r p.expected.table)

theorem heap_iff : Trace (prepareHeap r p) w ref t ↔
    Allocate r (initialization r p w) p.expected.table ref t := by
  rw [trace_iff,prepareHeap,seq_iff]
  constructor
  · rintro ⟨_,first,last⟩
    rw [init_iff.mp (trace_iff.mpr first)]
    exact table_iff.mp (trace_iff.mpr last)
  · exact fun yes => ⟨_,trace_iff.mp (init_iff.mpr rfl),trace_iff.mp (table_iff.mpr yes)⟩

theorem prepared_heap (start : Trace (prepareHeap r p) w ref t) :
    w.extendsHeap t ∧ Ready r t p.expected.table ref := by
  have ok := heap_iff.mp start
  obtain ⟨ref',other,alloc,ready,preserve⟩ := allocate r (initialization r p w) p.expected.table
  obtain ⟨rfl,rfl⟩ := unique start (heap_iff.mpr alloc)
  exact ⟨World.append (preserves r p w) preserve,ready⟩

def constPlan (strict : Bool) (name : String) (v : V) : Flow.Counter.Code Env Unit :=
  Flow.Counter.seq (Flow.Counter.edit fun env => env.declare (.script strict) (key name) .constant)
    (Flow.Counter.edit fun env => env.initialize (key name) v)

theorem const_ok {name : String} {v : V} (fresh : TopLevel.find (key name) e.locals = none) :
    Flow.Counter.Trace (constPlan strict name v) e () (TemporalYear.bind e name v) := by
  apply Flow.Counter.seq_iff.mpr
  refine ⟨e.push (key name) TopLevel.Kind.constant.initial,
    Flow.Counter.edit_iff.mpr ?_,Flow.Counter.edit_iff.mpr (TopLevel.initialize_head ..)⟩
  unfold TopLevel.Env.declare
  rw [fresh]; rfl

def optionCell (strict : Bool) (compact : Bool) (id : ObjectId) : Flow.Counter.Code Env Unit :=
  if compact then .done () else constPlan strict "options" (.object id)

def tableCell (strict : Bool) : Option ObjectId → Flow.Counter.Code Env Unit
  | none => .done ()
  | some i => constPlan strict "leapYears" (.object i)

def cells (strict : Bool) (p : TemporalYear.Program) (id : ObjectId) (ref : Option ObjectId) :
    Flow.Counter.Code Env Unit :=
  Flow.Counter.seq (constPlan strict "calendar" (str p.calendar.name))
    (Flow.Counter.seq (optionCell strict p.calendar.compact id) (tableCell strict ref))

theorem cells_ok : Flow.Counter.Trace (cells strict p i ref) ⟨o,[]⟩ () (locals o p i ref) := by
  apply Flow.Counter.seq_iff.mpr
  refine ⟨_,const_ok rfl,Flow.Counter.seq_iff.mpr ?_⟩
  unfold locals optionCell
  cases p.calendar.compact <;> cases ref
  · exact ⟨_,const_ok rfl,Flow.Counter.trace_iff.mpr .done⟩
  · exact ⟨_,const_ok rfl,const_ok rfl⟩
  · exact ⟨_,Flow.Counter.trace_iff.mpr .done,Flow.Counter.trace_iff.mpr .done⟩
  · exact ⟨_,Flow.Counter.trace_iff.mpr .done,const_ok rfl⟩

theorem cells_iff : Flow.Counter.Trace (cells strict p i ref) ⟨o,[]⟩ () e ↔
    e = locals o p i ref ∧ Constants strict p i ref e := by
  constructor
  · intro yes
    have eq := (Flow.Counter.unique yes cells_ok).2
    exact ⟨eq,by rw [eq]; exact (constants ..).1⟩
  · rintro ⟨rfl,_⟩; exact cells_ok

end JsProof.Test262.TemporalYearComposition

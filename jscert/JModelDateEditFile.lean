import JModelDateEditSeries
import JModelProgramLink

/-!
Source-bound setters have a nonempty contract on each live table.
They preserve the ready table and every existing node and slot. The
returned subject is fresh with respect to the whole initial world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.DateWrite
open Test262 Test262.DateSetter Objects Objects.Dates
open DateRealm (Holds Created)
open DateTable (Table Wrote Read)
open DateStatic (Ready)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching require require_iff)
variable {S : Type} {r : Table} {fn i j k : ObjectId} {w t u z : World S}
  {e old v out last : Epoch} {m : Method} {ns : List Epoch} {b : Birth}
  {q : DateSetter.Row} {xs ys rows : List DateSetter.Row}

variable {p : DateSetter.Program} {body src : String} {strict : Bool}

abbrev Subject := ObjectId × Epoch

def compile (r : Table) (p : DateSetter.Program) : Code (World S) Subject :=
  (make r p.start).bind fun pair => series r p.rows pair.1 pair.2

def History (r : Table) (fn : ObjectId) (p : DateSetter.Program)
    (w : World S) (result : Subject) (t : World S) :=
  ∃ i e a, New r fn w p.start i e a ∧
    DateSetter.Sequence r fn a i e p.rows t result.1 result.2

theorem compile_iff (pre : Ready r fn w) :
    ReadProgram.Trace (compile r p) w (j,v) t ↔ History r fn p w (j,v) t := by
  rw [ReadProgram.Trace,Flow.VM.execution_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨⟨i,e⟩,a,beginRun,more⟩
    have made := (new_iff pre).mp beginRun
    exact ⟨i,e,a,made,(series_iff (pre.preserved made.allocate.extendsOld)
      made.allocate.holds).mp more⟩
  · rintro ⟨i,e,a,made,more⟩
    exact ⟨(i,e),a,(new_iff pre).mpr made,
      (series_iff (pre.preserved made.allocate.extendsOld) made.allocate.holds).mpr more⟩

def Post (r : Table) (fn : ObjectId) (p : DateSetter.Program)
    (w : World S) (result : Subject) (t : World S) :=
  Ready r fn t ∧ Holds r.realm t result.1 result.2 ∧
    t.heap.nodes.length = w.heap.nodes.length + 1 + budget p.rows ∧
    ∀ id o, w.heap.node id = some o →
      t.heap.node id = some o ∧ t.internal id = w.internal id ∧ id ≠ result.1

theorem postcondition {result : Subject} (pre : Ready r fn w)
    (ran : History r fn p w result t) : Post r fn p w result t := by
  obtain ⟨i,e,a,made,more⟩ := ran
  have ra := pre.preserved made.allocate.extendsOld
  obtain ⟨ready,has,len⟩ := endState ra made.allocate.holds more
  refine ⟨ready,has,by rw [len,made.allocate.alloc,ClockRead.grow],?_⟩
  intro id o actual
  have ne : id ≠ i := by
    intro eq
    rw [eq,made.allocate.fresh] at actual
    cases actual
  obtain ⟨node,slot⟩ := made.allocate.extendsOld.2 id o actual
  obtain ⟨atEnd,same,away⟩ := across ra made.allocate.holds more node ne
  exact ⟨atEnd,same.trans slot,away⟩

def Certificate (body : String) (p : DateSetter.Program) : Prop :=
  ∀ (S : Type) (r : Table) (fn : ObjectId), (∃ w : World S, Ready r fn w) →
    ReadProgram.Total TemporalLex.lexAll DateSetter.parse (compile r) body p
      (fun w : World S => Ready r fn w) (Post r fn p)

def Source (strict : Bool) (src : String) :=
  ∃ header body p, src = script strict (header ++ body) ∧ headerOK header = true ∧
    p.rows.isEmpty = false ∧ Certificate body p

theorem file : DateSetter.Pass strict src ↔ Source strict src := by
  constructor
  · rintro ⟨tokens,q,⟨header,input,same,comment,lex⟩,parsed,rows,all⟩
    refine ⟨header,input,q,same,comment,rows,?_⟩
    intro S r fn live
    refine ⟨live,?_⟩
    intro h pre
    obtain ⟨i,e,a,t,j,v,made,ran,_⟩ := all S r fn h pre
    have history : History r fn q h (j,v) t := ⟨i,e,a,made,ran⟩
    exact ⟨(j,v),t,(ReadProgram.actual_of_parse lex parsed).mpr ((compile_iff pre).mpr history),
      postcondition pre history⟩
  · rintro ⟨header,input,q,same,comment,rows,all⟩
    obtain ⟨ts,lex,parsed⟩ := (all Unit _ _ ⟨_,DateStatic.Example.ready ()⟩).parsed
    refine ⟨ts,q,⟨header,input,same,comment,lex⟩,parsed,rows,?_⟩
    intro S r fn h pre
    obtain ⟨⟨j,v⟩,t,trace,_,held,_⟩ := (all S r fn ⟨h,pre⟩).all _ pre
    obtain ⟨i,e,a,made,ran⟩ := (compile_iff pre).mp (ReadProgram.actual_iff.mp trace).2
    exact ⟨i,e,a,t,j,v,made,ran,held⟩

end JsProof.JSCert.Registered.DateWrite

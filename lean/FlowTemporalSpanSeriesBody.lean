import FlowTemporalSpanSeriesOperand

/-!
Supply arguments before entry. After the brand check, copy the operand,
allocate any required default options and invoke the calculation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSpanSeriesComposition
open Objects Objects.Temporal TemporalSpanSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.Options (Measure Field Step)
open TemporalPrecision (Bag Pristine Inspect Seen Bound Env Context)
open Objects.Temporal.SpanSeries (Units Request)
open GeneratorMeta (V)
open TemporalShiftSeries (Host Api)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u v z : World S} {m : Host} {fn i j : ObjectId}
  {r : Realm} {f : Family} {a b : Point} {strict since : Bool} {q : Query} {s : Units}
  {d : Duration} {ctx : Context} {loc dest : Env ObjectId} {bag : Bag} {sys : Machine S}
  {arg : Operand} {p : TemporalSpanSeries.Program} {src : Source} {x : String} {value : V}

open TemporalDeltaComposition (stored slot_step copy copy_iff after_create spawned)
open TemporalPrecisionComposition (supply supply_iff defaults defaults_iff setup allocation_order)
open TemporalInvalidComposition (gate gate_step)
open TemporalDelta (site)
open TemporalPrecision (Setup)

def vector (x : V) (bag : Bag) (current : Option ObjectId) : List V :=
  match current with
  | some k => [x,.object k]
  | none => match bag with
    | .missing => [x,.undef]
    | _ => [x]

theorem argv (bag : Bag) (x : V) (i : ObjectId) :
    vector x bag (TemporalPrecisionComposition.identifier bag i) = arguments x i bag := by cases bag <;> rfl

def applyMethod (r : Realm) (fn : ObjectId) (a b : Point) (i : ObjectId)
    (value : V) (q : Query) : Code S Unit :=
  (supply r fn q.bag).bind fun current =>
    seq (gate (site a q.since) i (vector value q.bag current)) <|
      seq (stored i a.payload) <| seq (copy r b) <|
        (defaults r fn q.bag current).bind (finish q r a b)

def Applied (r : Realm) (fn : ObjectId) (a b : Point) (i : ObjectId)
    (value : V) (q : Query) (w z : World S) : Prop :=
  ∃ opt t u v, Setup r fn q.bag w b opt t u v ∧
    TemporalInvalid.Enters (site a q.since) t i (arguments value opt q.bag) ∧
    t.internal i = some a.payload ∧ Finished q r a b opt v z

theorem body_iff : Flow.Runs sys (applyMethod r fn a b i value q) w () z ↔
    Applied r fn a b i value q w z := by
  rw [applyMethod,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨current,t,early,start⟩
    obtain ⟨entered,rest⟩ := gate_step.mp start
    obtain ⟨receiver,body⟩ := slot_step.mp rest
    obtain ⟨u,other,tail⟩ := seq_iff.mp body
    obtain ⟨opt,v,late,inspect⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨rfl,defaulted⟩ := defaults_iff.mp late
    rw [argv] at entered
    exact ⟨opt,t,u,v,setup (supply_iff.mp early) (copy_iff.mp other) defaulted,
      entered,receiver,finish_iff.mp inspect⟩
  · rintro ⟨opt,t,u,v,setup,entered,receiver,ok⟩
    rw [← argv] at entered
    exact ⟨_,_,supply_iff.mpr setup.supplied,gate_step.mpr ⟨entered,slot_step.mpr
      ⟨receiver,seq_iff.mpr ⟨_,copy_iff.mpr setup.copied,Flow.Runs.bind_iff.mpr
        ⟨_,_,defaults_iff.mpr ⟨rfl,setup.defaults⟩,finish_iff.mpr ok⟩⟩⟩⟩⟩

theorem frame (run : Call strict r fn a b i loc arg value q w z) :
    w.extendsHeap z ∧ z.heap.nodes.length = w.heap.nodes.length + 3 ∧
    z.symbol = w.symbol ∧
    ∃ s d, Correct q a b d s ∧ z.internal (w.heap.nodes.length + 2) = some (.duration d) := by
  obtain ⟨_,_,_,_,s,d,_,h,_,_,_,_,made,stored,ok⟩ := run.invoke
  obtain ⟨id,count,sym⟩ := spawned made
  obtain ⟨sz,old,_⟩ := allocation_order h
  rw [id,sz] at stored
  exact ⟨World.append h.before (World.append h.after (after_create made).1),
    count.trans (congrArg (·+1) sz),sym.trans old,s,d,ok,stored⟩

end JsProof.Test262.TemporalSpanSeriesComposition

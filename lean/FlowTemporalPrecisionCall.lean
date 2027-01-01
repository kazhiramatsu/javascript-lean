import FlowTemporalPrecisionSetup
import FlowTemporalDeltaCall

/-!
Resolve the method on a branded pair. Enter with the actual argument
vector, copy the second operand, read every option and then observe
the result. Prove the full call correspondence in both directions for
arbitrary input and output worlds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecisionComposition
open Objects Objects.Temporal TemporalPrecision
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live)
open TemporalRound (Point Held Created)
open TemporalDelta (Pair site operand)
open TemporalConstruct (Literal)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open Values (Text)
open Precision (Fields Settings)
variable {S : Type} {w t u v z : World S} {r : TemporalInvalid.Realm}
  {strict helper since : Bool} {p : TemporalPrecision.Program}
  {sys : Machine S} {i j k fn : ObjectId} {a b : Point}
  {q : Query} {s : Settings} {bag : Bag} {d : Duration} {f : Family}
  {ctx : Context} {loc dest : Env ObjectId}

open TemporalDeltaComposition (dispatch dispatch_step entry_iff copy copy_iff
  after_create valid spawned)

def method (strict : Bool) (r : TemporalInvalid.Realm) (fn : ObjectId)
    (a b : Point) (i j : ObjectId) (q : Query) : Code S Unit :=
  seq (dispatch strict q.since r a b i j) <|
    (supply r fn q.bag).bind fun current =>
      TemporalDeltaComposition.enter q.since a b i j (arguments q.bag j current) <|
        seq (copy r b) ((defaults r fn q.bag current).bind (finish q r a b))

theorem call_iff :
    Flow.Runs sys (method strict r fn a b i j q) w () z ↔ Call strict r fn a b i j q w z := by
  rw [method,dispatch_step]
  constructor
  · rintro ⟨ctx,resolved,callable,lookup,rest⟩
    obtain ⟨current,t,early,start⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨entered,receiver,operand,body⟩ := entry_iff.mp start
    obtain ⟨u,other,tail⟩ := seq_iff.mp body
    obtain ⟨opt,v,late,inspect⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨rfl,defaulted⟩ := defaults_iff.mp late
    rw [argv] at entered
    have setup := setup (supply_iff.mp early) (copy_iff.mp other) defaulted
    obtain ⟨s,d,seen,⟨id,made,read⟩,ok⟩ := (finish_iff ctx).mp inspect
    exact ⟨ctx,resolved,callable,lookup,opt,t,u,v,s,d,id,setup,entered,receiver,operand,
      seen,made,read,ok⟩
  · intro run
    obtain ⟨opt,t,u,v,s,d,id,setup,entered,left,right,seen,made,read,ok⟩ := run.invoke
    refine ⟨run.held,run.resolved,run.callable,run.lookup,Flow.Runs.bind_iff.mpr
      ⟨_,_,supply_iff.mpr setup.supplied,entry_iff.mpr ⟨?_,left,right,
        seq_iff.mpr ⟨_,copy_iff.mpr setup.copied,Flow.Runs.bind_iff.mpr
          ⟨_,_,defaults_iff.mpr ⟨rfl,setup.defaults⟩,
            (finish_iff run.held).mpr ⟨s,d,seen,⟨id,made,read⟩,ok⟩⟩⟩⟩⟩⟩
    rw [argv]
    exact entered

theorem push_count {obj : Object} {payload : Option Payload} :
    (w.push obj payload).heap.nodes.length = w.heap.nodes.length + 1 := by
  change (w.heap.nodes ++ [obj]).length = _
  rw [List.length_append,List.length_singleton]

theorem allocation_order (h : Setup r fn bag w b i t u v) :
    v.heap.nodes.length = w.heap.nodes.length + 2 ∧ v.symbol = w.symbol ∧
      i = (if bag.supplied then w.heap.nodes.length else w.heap.nodes.length + 1) ∧
      v.internal (if bag.supplied then w.heap.nodes.length + 1 else w.heap.nodes.length) =
        some b.payload := by
  obtain ⟨early,⟨j,made,held⟩,late,_,_,_,_⟩ := h
  obtain ⟨rfl,count,symbol⟩ := spawned made
  have read := held.slot
  unfold Before at early
  unfold After at late
  cases style : bag.supplied with
  | true =>
    rw [style,ite_eq_left rfl] at early late
    obtain ⟨_,rfl,rfl⟩ := early
    cases late
    rw [push_count] at count read
    exact ⟨count,symbol,rfl,read⟩
  | false =>
    rw [style,ite_eq_right (by decide)] at early late
    cases early
    obtain ⟨_,rfl,rfl⟩ := late
    have uv := (World.push_state u (bag.object r fn) none).2.2.2
    have kept := (uv.2 _ _ made.2.2.2.1).2.trans read
    refine ⟨?_,symbol,count,kept⟩
    rw [push_count,count]

theorem call_frame (run : Call strict r fn a b i j q w z) :
    w.extendsHeap z ∧ z.heap.nodes.length = w.heap.nodes.length + 3 ∧
    z.symbol = w.symbol ∧
    ∃ s d, Correct q a b d s ∧ z.internal (w.heap.nodes.length + 2) = some (.duration d) := by
  obtain ⟨_,_,_,_,s,d,_,h,_,_,_,_,made,stored,ok⟩ := run.invoke
  obtain ⟨id,count,sym⟩ := spawned made
  obtain ⟨sz,old,_⟩ := allocation_order h
  rw [id,sz] at stored
  exact ⟨World.append h.before (World.append h.after (after_create made).1),
    count.trans (congrArg (·+1) sz),sym.trans old,s,d,ok,stored⟩

end JsProof.Test262.TemporalPrecisionComposition

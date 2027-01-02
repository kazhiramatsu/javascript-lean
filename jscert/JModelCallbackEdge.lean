import JModelCallbackEdgeEdit
import JModelCallbackEvent

/-!
The reduction branch allocates and pushes a fresh pair before it
throws. Preserve the actual pre-call heap and the array left in the
catch block, linking this nested push to the final recorded invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CallbackEdge
open Test262 CallbackSegment Test262.ArrayEdge Flow
open GeneratorMeta (unpack)
open IteratorCells (Memory)
open IteratorCells.Id (source control)
open Objects.ArrayCallback (Trail)
variable {f : Fold} {h t : Memory} {tr : Trail IteratorCells.State}

def Stored (h : Memory) (x idx : Values.Datum) (t : Memory) :=
  ∃ j first result, h.node j = none ∧ h.allocate (pair x idx) = (j,first) ∧
    first.node j = some (pair x idx) ∧
    VM.Trace Linear.expansion (VM.start (EditSchedule.invoke
      (ArrayMethods.edit IteratorMutate.edit) (push control [.object j]) 2) first)
      (VM.start (.done (.normal result)) t)

theorem stored {x idx} (ok : record h x idx = some t) : Stored h x idx t := by
  obtain ⟨_,j,first,result,absent,init,read,ran⟩ := recorded ok
  exact ⟨j,first,result,absent,init,read,ArrayMethods.edit_iff.mpr ran⟩

theorem pushed {fn : Objects.ArrayCallback.Invocation} {x idx stop out}
    (args : fn.args = [.object control,.primitive x,.primitive idx,.object source])
    (found : GeneratorMeta.strict (.primitive x) (.primitive stop) = true)
    (ran : invoke stop h fn = some (out,t)) :
    record h x idx = some t ∧ out = .throwValue (.object control) := by
  unfold invoke at ran
  obtain ⟨_,_,rest⟩ := unpack ran
  rw [args] at rest
  obtain ⟨_,_,pushCall⟩ := unpack rest
  obtain ⟨_,saved,answer⟩ := unpack pushCall
  rw [ite_eq_left found] at answer
  cases answer
  exact ⟨saved,rfl⟩

def AtStop (f : Fold) (h : Memory) (tr : Trail IteratorCells.State) :=
  ∃ xs ev fn x idx, ev.call = some fn ∧
    fn.args = [.object control,.primitive x,.primitive idx,.object source] ∧
    GeneratorMeta.strict (.primitive x) (.primitive f.stopping) = true ∧
    ∃ site : Site (ops f) h request tr xs ev [],
    ∃ item before,
      site.loop.probe site.live ev.index = some (.normal (some item),before) ∧
      record before x idx = some tr.heap ∧ Stored before x idx tr.heap ∧
      invoke f.stopping before fn = some (.throwValue (.object control),tr.heap) ∧
      tr.result = .throwValue (.object control)

theorem stop (run : Whole (ops f) h request tr) (last : f.FinalCall tr) : AtStop f h tr := by
  obtain ⟨xs,ev,fn,_,x,idx,order,sent,args,_,found⟩ := last
  obtain ⟨site⟩ := run.at_event (ev := ev) (ys := []) order
  obtain ⟨item,before,out,finish,probe,_,body,_,used⟩ := site.invoked sent
  obtain ⟨saved,rfl⟩ := pushed args found body
  have pairEq : (Objects.Completion.throwValue (.object control),finish) =
      (site.turn.result,site.turn.heap) := Option.some.inj used
  have stopEq : Objects.ArrayCallback.nextStep site.turn.result =
      .finish (.throwValue (.object control)) := by
    rw [← show Objects.Completion.throwValue (.object control) = site.turn.result from
      congrArg Prod.fst pairEq]
    rfl
  obtain ⟨answer,heap,_⟩ := site.last stopEq
  have eq : finish = tr.heap := (congrArg Prod.snd pairEq).trans heap.symm
  subst finish
  exact ⟨xs,ev,fn,x,idx,sent,args,found,site,item,before,probe,saved,stored saved,body,answer⟩

def Collected (f : Fold) (tr : Trail IteratorCells.State) :=
  ∃ h, f.setup = some h ∧ f.begin h = true ∧
    Bounded (ops f) h request 16 tr ∧ f.observed tr = true ∧ AtStop f h tr

theorem collected_iff : Collected f tr ↔ f.Complete tr := by
  constructor
  · rintro ⟨h,start,ready,run,seen,xs,ev,fn,x,idx,sent,args,found,site,_,before,_,saved,_⟩
    obtain ⟨exec,limit⟩ := bounded_iff.mp run
    exact ⟨h,start,ready,exec,limit,seen,xs,ev,fn,before,x,idx,site.order,sent,args,saved,found⟩
  · rintro ⟨h,start,ready,exec,limit,seen,last⟩
    have run := bounded_iff.mpr ⟨exec,limit⟩
    exact ⟨h,start,ready,run,seen,stop run.whole last⟩

def Seen : ArrayEdge.Program → Prop
  | .edit p => ∃ z, Edited p z
  | .collect f => ∃ tr, Collected f tr

theorem seen_iff {p : ArrayEdge.Program} : Seen p ↔ Completed p := by
  cases p with
  | edit => exact exists_congr fun _ => edited_iff
  | collect => exact exists_congr fun _ => collected_iff

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {helper mode : Bool} {src : String} :
    Pass helper mode src ↔ Accepted sys s lexAll parse mode src (fun p =>
      helper = p.helper ∧ Seen p) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => seen_iff.symm

end JsProof.JSCert.Registered.CallbackEdge

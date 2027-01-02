import JModelCallbackEvent
import Test262ArrayBrands

/-!
The second probe, if present, starts with the first probe's exact heap
and can append to the same event history. Each invocation is tied to the
actual tag lookup or exact single-digit comparison at its own input heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CallbackBrands
open Test262 CallbackSegment Test262.ArrayBrands
open GeneratorMeta (key num flag unpack)
open IteratorCells (Memory)
open IteratorCells.Id (root source arrayProto mapFn)
open Objects.ArrayCallback (Trail)
open ArrayThis (methodName methodId)
variable {p : ArrayBrands.Program} {i : Objects.ObjectId} {b : Probe} {h z : Memory}
  {tr : Trail IteratorCells.State}

def Answer (b : Predicate) (h : Memory) (x : Objects.Value)
    (reply : Objects.Completion Objects.Value) (z : Memory) : Prop :=
  match b with
  | .tag want =>
    Objects.Get IteratorCells.invoke h root (key "toString") (.object root) h.nodes.length
      (.normal (.object textId),h) ∧
    ∃ v, Objects.Tagging.Describes tagging h (.object source) (.normal v,z) ∧
      reply = .normal (flag (GeneratorMeta.strict (.primitive (.text want)) v))
  | .digit k =>
    ∃ d, d < 10 ∧ x = .primitive (.text [48+d]) ∧
      reply = .normal (flag ((Values.Number.ofNat d).gt (.ofNat k))) ∧ z = h

theorem answer {fn : Objects.ArrayCallback.Invocation} {pred : Predicate} {result}
    (run : invoke pred i h fn = some (result,z)) :
    fn.callback = .object i ∧ ∃ x idx, fn.args = [x,idx,.object source] ∧ Answer pred h x result z := by
  unfold invoke at run
  obtain ⟨_,check,rest⟩ := unpack run
  refine ⟨of_decide_eq_true (GeneratorMeta.guarded check),?_⟩
  cases args : fn.args with
  | nil => rw [args] at rest; cases rest
  | cons v more =>
    cases more with
    | nil => rw [args] at rest; cases rest
    | cons idx tail =>
      cases tail with
      | nil => rw [args] at rest; cases rest
      | cons target last =>
        cases target with
        | primitive | symbol => rw [args] at rest; cases rest
        | object id =>
          cases last with
          | cons => rw [args] at rest; cases rest
          | nil =>
            rw [args] at rest
            obtain ⟨_,check,post⟩ := unpack rest
            cases of_decide_eq_true (GeneratorMeta.guarded check)
            refine ⟨v,idx,rfl,?_⟩
            cases pred with
            | tag => exact tag_uses_symbol post
            | digit k =>
              obtain ⟨n,got,done⟩ := unpack post
              cases done
              cases v with
              | object | symbol => cases got
              | primitive datum =>
                cases datum with
                | text units =>
                  cases units with
                  | nil => cases got
                  | cons u tail =>
                    cases tail with
                    | cons => cases got
                    | nil =>
                      obtain ⟨d,small,same,rfl⟩ := digit_iff.mp got
                      exact ⟨d,small,congrArg (fun j => Objects.Value.primitive (.text [j])) same,
                        rfl,rfl⟩
                | _ => cases got

def Visit (p : ArrayBrands.Program) (i : Objects.ObjectId) (b : Probe)
    (h : Memory) (tr : Trail IteratorCells.State) :=
  checkStart p h = true ∧
  Objects.Get IteratorCells.invoke h source Objects.Assign.lengthKey (.object source) h.nodes.length
    (.normal (num p.receiver.length),h) ∧
  Objects.Get IteratorCells.invoke h arrayProto (key (methodName p.method)) (.object arrayProto)
    h.nodes.length (.normal (.object methodId),h) ∧
  Bounded (ops b.body i) h (request p.method i) p.receiver.length tr ∧ observe b.goal tr = true ∧
  ∀ xs ev ys fn, tr.events = xs ++ ev :: ys → ev.call = some fn →
    ∃ site : Site (ops b.body i) h (request p.method i) tr xs ev ys,
    ∃ x before result finish,
      site.loop.probe site.live ev.index = some (.normal (some x),before) ∧
      (ops b.body i).invoke before fn = some (result,finish) ∧
      fn.callback = .object i ∧ fn.args = [x,num ev.index,.object source] ∧
      Answer b.body before x result finish

theorem visit_iff : Visit p i b h tr ↔ Checked p i b h tr := by
  constructor
  · rintro ⟨start,_,_,run,seen,_⟩
    obtain ⟨exec,limit⟩ := bounded_iff.mp run
    exact ⟨start,exec,limit,seen,fun _ mem => trace_bound (b := b) start exec mem⟩
  · intro ok
    obtain ⟨size,method⟩ := reads_before_visiting ok
    obtain ⟨start,exec,limit,seen,_⟩ := ok
    have run := bounded_iff.mpr ⟨exec,limit⟩
    refine ⟨start,size,method,run,seen,?_⟩
    intro xs ev ys fn order sent
    obtain ⟨site⟩ := run.whole.at_event order
    obtain ⟨x,before,result,finish,read,planned,body,_⟩ := site.invoked sent
    obtain ⟨called,arg,idx,args,reply⟩ := answer (pred := b.body) (i := i) body
    have pair : x = arg ∧ num ev.index = idx := by
      unfold Objects.ArrayCallback.Loop.callFor at planned
      split at planned
      · obtain ⟨_,_,same⟩ := Objects.Assign.map_some planned
        cases same; cases args
      · cases planned
        exact ⟨(List.cons.inj args).1,(List.cons.inj (List.cons.inj args).2).1⟩
    obtain ⟨rfl,rfl⟩ := pair
    exact ⟨site,x,before,result,finish,read,body,called,args,reply⟩

theorem boxed {s k v start ev}
    (init : setup p.method p.receiver = some start) (kind : p.receiver = .boxed s k v)
    (run : Visit p i b h tr) (mem : ev ∈ tr.events) : ev.index < k :=
  no_inherited_index init kind (visit_iff.mp run) mem

def Seen (p : ArrayBrands.Program) (z : Memory) :=
  ∃ h tr, setup p.method p.receiver = some h ∧ Visit p mapFn p.first h tr ∧
    match p.second with
    | none => tr.heap = z
    | some q => ∃ next, Visit p secondId q tr.heap next ∧ next.heap = z

theorem seen_iff : Seen p z ↔ Complete p z := by
  unfold Seen Complete
  refine exists_congr fun h => exists_congr fun tr => and_congr_right fun _ =>
    and_congr visit_iff ?_
  cases p.second with
  | none => rfl
  | some q => exact exists_congr fun _ => and_congr visit_iff Iff.rfl

open Flow Flow.Callback

theorem continued {q next} (first : Visit p mapFn p.first h tr)
    (second : Visit p secondId q tr.heap next) (log : List Objects.ArrayCallback.Event) :
    VM.Trace (Profile.machine (ops p.first.body mapFn)).expand
      (VM.start (Profile.bounded (ops p.first.body mapFn) (request p.method mapFn)
        p.receiver.length) ⟨h,log⟩)
      (VM.start (.done tr.result) (after tr log)) ∧
    VM.Trace (Profile.machine (ops q.body secondId)).expand
      (VM.start (Profile.bounded (ops q.body secondId) (request p.method secondId)
        p.receiver.length) (after tr log))
      (VM.start (.done next.result) (after next (after tr log).log)) :=
  ⟨first.2.2.2.1 log,second.2.2.2.1 (after tr log).log⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {helper mode : Bool} {src : String} :
    Pass helper mode src ↔ Accepted sys s lexAll parse mode src (fun p =>
      helper = false ∧ ∃ z, Seen p z) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => seen_iff.symm

end JsProof.JSCert.Registered.CallbackBrands

import JModelArraySortVisit
import Test262ArraySortHooks

/-!
A source accessor in the visit phase sees the current input heap. Its
log update precedes every write. A hit in the write phase instead logs
the rendered argument. Both observations keep the original receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SortHooks
open Test262 Test262.ArraySortHooks
open IteratorCells (Memory)
open IteratorCells.Id (source)
open GeneratorMeta (key)
open ArrayThis (methodId)
open Objects.Assign (indexKey)
open SortPhases (Visit indices)
variable {p : ArraySortHooks.Program} {q : Objects.ArraySort.Plan}
  {h t : Memory} {xs ys : List Objects.Value} {k : Nat}

theorem origin (ok : SortPhases.Prepared p.ops h request (.normal q) t) :
    q.method = .sort ∧ q.source = source ∧ q.target = source := by
  have done := SortPhases.prepared_iff.mp ok
  have box : Objects.ArraySearch.toObject p.ops.range.edit.base h request.receiver =
      some (.normal source,h) := rfl
  have compare : p.ops.comparison h request.comparator = some (some ArrayCopy.defaultKey) := rfl
  rw [Objects.ArraySort.prepare,compare] at done
  dsimp only [Bind.bind,Option.bind] at done
  rw [box] at done
  dsimp only [Option.bind,Objects.Outcome.bind] at done
  obtain ⟨⟨measured,u⟩,_,eq⟩ := Objects.Assign.bind_some_iff.mp done
  cases measured with
  | normal n => cases eq; exact ⟨rfl,rfl,rfl⟩
  | _ => cases eq

theorem load (sort : q.method = .sort) (receiver : q.source = source)
    (hit : Visit p.ops q (h,xs) k (t,ys)) (found : inherited h (indexKey k)) :
    ys = xs ++ [.primitive p.read] ∧
    Objects.Get p.calls h source (indexKey k) (.object source) h.nodes.length
      (.normal (.primitive p.read),t) ∧ Logged h p.logged t := by
  have has : p.ops.range.edit.base.has h source (indexKey k) = some (.normal true,h) := by
    change (Objects.search h source (indexKey k) h.nodes.length).map
      (fun result => (Objects.Completion.normal result.isSome,h)) = _
    rw [found]; rfl
  have step := (SortPhases.visit_iff.mp hit).2
  rw [Objects.ArraySort.advance,sort,receiver] at step
  dsimp only [Objects.ArrayEdit.probe,Objects.ArraySearch.probe] at step
  rw [has] at step
  dsimp only [Option.bind,Objects.Outcome.bind,Objects.ArraySearch.read] at step
  obtain ⟨_,read,eq⟩ := Objects.Assign.map_some step
  obtain ⟨⟨state,u⟩,get,rfl⟩ := Objects.Assign.map_some read
  cases state with
  | normal v =>
    cases eq
    obtain ⟨actual,rfl,log⟩ := getter_body (p := p) found get
    exact ⟨rfl,actual,log⟩
  | _ => cases eq

theorem store {v} (hit : ArrayActions.Move p.ops.range h (.edit (.put source k v)) t)
    (found : inherited h (indexKey k)) :
    Objects.Set p.calls h source (indexKey k) v (.object source) h.nodes.length (.normal true,t) ∧
    ∃ s, ObjectBox.text v = some s ∧ Logged h (p.introText ++ s) t :=
  setter_body found (ArrayActions.move_iff.mp hit)

def Finished (p : ArraySortHooks.Program) (t : Memory) :=
  ∃ h q u live xs ys, p.Start h ∧ Reads h source (key "sort") (.object methodId) ∧
    SortPhases.Prepared p.ops h request (.normal q) u ∧ q.method = .sort ∧
    q.source = source ∧ q.target = source ∧
    Series.Path (Visit p.ops q) (u,[]) (indices 0 q.length) (live,xs) ∧
    SortPhases.Arranged q live xs ys ∧
    Series.Path (ArrayActions.Move p.ops.range) live (Objects.ArraySort.script q ys) t ∧
    t.extra.bad = false ∧ ∀ a ∈ p.assertions, a.Holds t

theorem finished_iff : Finished p t ↔ p.Completed t := by
  constructor
  · rintro ⟨h,q,u,live,xs,ys,start,read,prep,_,_,target,collect,arrange,write,after⟩
    have steps := RangeWalk.run_iff.mp (ArrayActions.range_iff.mpr write)
    have visits := SortPhases.collected_iff.mp (SortPhases.path_iff.mpr ⟨rfl,collect⟩)
    refine ⟨h,q.length,start,read,?_,after⟩
    have run := Objects.ArraySort.Executes.ordered (SortPhases.prepared_iff.mp prep) visits
      (SortPhases.arranged_iff.mp arrange) steps
    change Objects.ArraySort.Executes _ _ _ (.normal (.object q.target),t) _ at run
    rw [target] at run
    exact run
  · rintro ⟨h,_,start,method,done,after⟩
    obtain ⟨q,u,v,xs,ys,prep,collect,arrange,_,_,write⟩ := SortPhases.ordered_iff.mpr done
    obtain ⟨mode,src,target⟩ := origin prep
    obtain ⟨rfl,visits⟩ := SortPhases.path_iff.mp collect
    exact ⟨h,q,u,v,xs,ys,start,method,prep,mode,src,target,visits,arrange,write,after⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool} {src : String} :
    Pass mode src ↔ Accepted sys s lexAll parse mode src (fun p => ∃ t, Finished p t) :=
  Series.file fun _ => exists_congr fun _ => finished_iff.symm

end JsProof.JSCert.Registered.SortHooks

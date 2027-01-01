import FlowClassAccessorStage
import FlowClassOrdinaryGet
import FlowClassOrdinarySet

/-! Check the accessor closure identity and dispatch the actual call.
    A getter is pure here and a setter stores its argument in the
    selected binding. No other call is a successful observation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassAccessorKeys.AccessorFlow
open Values (Text)
open Objects
open GeneratorMeta (V key num)
open ObjectBox (World State)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test isolate isolate_eq)
open SuperMethod.MethodFlow (Code Answer Dispatcher)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Framed (save then_map then_cmd then_heap then_value)
open ClassStatic (StateAfter Kind)
open ClassStatic.StaticFlow (blank blank_effect)

def invoke (p : Program) (s : Stage) : Dispatcher := fun id _ args =>
  match s.classOf id,args with
  | some .getter,[] => .done (.normal (literal p.getter.result))
  | some .setter,[v] =>
    .read fun h => .write (ObjectBox.put h p.keys.slot v) (.done (.normal .undef))
  | _,_ => .done .typeError

theorem dispatch (p s) :
    Flow.OrdinaryAccess.Dispatches machine (invoke p s) (call p s) := by
  intro fn self args h answer t
  rw [Flow.Linear.runs_iff]
  dsimp only [invoke,call]
  cases s.classOf fn with
  | none => rfl
  | some k => cases k <;> rcases args with _|⟨_,_|_⟩ <;> rfl

def inspect (s : Stage) (site : Site) (kind : ClassStatic.Kind) : Code ObjectId :=
  insist (targets s site) <|
  .read fun h =>
  fetch (h.node (site.selected s)) fun o =>
  fetch (o.own site.key) fun
    | .accessor g b _ _ =>
      fetch (if kind = .getter then g else b) fun fn =>
      insist (decide (s.classOf fn = some kind)) (.done fn)
    | _ => .blocked "expected an accessor"

theorem inspect_effect (s site kind) :
    effect (inspect s site kind) s.heap = (handle s site kind).map (save (fun _ => s.heap)) := by
  rw [inspect,handle]
  cases targets s site with
  | false => rfl
  | true =>
    dsimp only [insist]
    rw [ite_eq_left rfl,effect]
    cases s.heap.node (site.selected s) with
    | none => rfl
    | some o =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      cases o.own site.key with
      | none => rfl
      | some d =>
        cases d with
        | data => rfl
        | accessor g b e c =>
          dsimp only [fetch,Option.bind_some]
          cases if kind = .getter then g else b with
          | none => rfl
          | some fn =>
            dsimp only [fetch,Option.bind_some]
            cases decide (s.classOf fn = some kind) <;> rfl

def read (p : Program) (s : Stage) (site : Site) : Code Answer :=
  Flow.OrdinaryAccess.get (invoke p s) (site.selected s) site.key
    (.object (site.selected s)) s.heap.nodes.length

theorem read_effect (p : Program) {s site fn} (hit : handle s site .getter = some fn) :
    effect (read p s site) s.heap = some (.normal (literal p.getter.result),s.heap) :=
  Flow.Linear.runs_iff.mp ((Flow.OrdinaryAccess.get_iff (dispatch p s) ..).mpr
    (Objects.get_iff.mp (Handled.get p (handle_iff.mp hit))))

def write (p : Program) (s : Stage) (site : Site) (v : V) :
    Code (Objects.Completion Bool) :=
  Flow.OrdinaryAccess.set (invoke p s) (site.selected s) site.key v
    (.object (site.selected s)) s.heap.nodes.length

theorem write_effect (p : Program) (v : V) {s site fn} (hit : handle s site .setter = some fn) :
    effect (write p s site v) s.heap = some (.normal true,ObjectBox.put s.heap p.keys.slot v) :=
  Flow.Linear.runs_iff.mp ((Flow.OrdinaryAccess.set_iff (dispatch p s) ..).mpr
    (Objects.set_iff.mp (Handled.set p v (handle_iff.mp hit))))

end JsProof.Test262.ClassAccessorKeys.AccessorFlow

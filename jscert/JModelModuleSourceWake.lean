import JModelModuleSourceQueue
import JModelModuleSourceInspect

/-!
Run the awaited source and asyncTest reactions on one task store. The
body, source and ignored listener promises occupy three distinct slots.
Expose the two orders of registration and settlement explicitly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SourceWake
open Test262 Test262.ModuleSourceAwait
open ModuleSourceRealm (moduleObject)
open SourceQueue (update update_eq)
open Flow (Runs)
open Flow.Linear (machine Code store store_iff)
variable {early : Bool} {id : Objects.ObjectId} {s t : Engine}

def announce (id : Objects.ObjectId) : Code Engine Unit :=
  update fun s => s.settle 1 (response id)

def listen : Code Engine Unit :=
  (update fun s => s.subscribe 1 .inspect).bind fun _ =>
    update fun s => s.alloc.subscribe 0 .done

def schedule (early : Bool) (id : Objects.ObjectId) : Code Engine Unit :=
  .write ({} : Engine).alloc.alloc
    (if early then (announce id).bind fun _ => listen
     else listen.bind fun _ => announce id)

theorem schedule_eq (s : Engine) :
    store (schedule early id) s = register early id := by
  cases early <;> rfl

theorem schedule_iff :
    Runs machine (schedule early id) s () t ↔ register early id = some t := by
  rw [store_iff,schedule_eq]

def inspect : Code Engine Unit :=
  .read fun s =>
    match s.queue with
    | [(.inspect,.fulfilled (.object id))] =>
      Flow.Linear.fetch (observed id) fun result =>
        Flow.Linear.insist (result.1 == GeneratorMeta.ascii "object")
          (.write {s with queue := []} (update fun t => t.settle 0 completed))
    | _ => .blocked "missing source fulfillment"

theorem inspect_iff (q : s.queue = [(.inspect,response moduleObject)]) :
    Runs machine inspect s () t ↔ resume s = some t := by
  rw [store_iff,inspect,Flow.Linear.store_read,resume,q]
  change store (.write {s with queue := []} (update fun t => t.settle 0 completed)) s = some t ↔
    ({s with queue := []} : Engine).settle 0 completed = some t
  rw [Flow.Linear.store_write,update_eq]

def done : Code Engine Unit :=
  .read fun s =>
    match s.queue with
    | [(.done,.fulfilled (.scalar .undef))] =>
      .write {s with queue := []} (update fun t => t.settle 2 completed)
    | _ => .blocked "missing harness notification"

theorem done_iff (q : s.queue = [(.done,completed)]) :
    Runs machine done s () t ↔ report s = some t := by
  rw [store_iff,done,Flow.Linear.store_read,report,q]
  change store (.write {s with queue := []} (update fun t => t.settle 2 completed)) s = some t ↔
    ({s with queue := []} : Engine).settle 2 completed = some t
  rw [Flow.Linear.store_write,update_eq]

end JsProof.JSCert.Registered.SourceWake

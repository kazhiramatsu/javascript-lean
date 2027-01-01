import FlowClassArrayForwardSearch
import FlowClassInheritedInterrupt

/-! The resolved operation chooses either a closure request or the
    ordinary search program. Both execute with the same argument object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ForwardScripts.ForwardFlow
open Objects
open FrameScripts (Table Closure)
open Flow.Linear (effect fetch insist emit)
open Flow.Linear.Query (Reads)
open Flow (Runs)
open Flow.Callback.Entry (includeHeap Account Change)
open FrameComposition (MachineCode World)

abbrev runtime (strict : Bool) := Flow.Callback.Entry.machine (FrameComposition.run strict)
abbrev Log := List Objects.ArrayCallback.Event

def dispatch (strict : Bool) (i : ObjectId) : Work → MachineCode (Objects.Completion V)
  | .callback fn kind arg =>
    Flow.Callback.Entry.invoke fn (FrameScripts.ops strict fn)
      ⟨kind,.object i,.object fn.id,arg⟩ SearchScripts.budget
  | .search kind needle => includeHeap (search i kind needle)

theorem dispatch_exact (strict i job h) :
    Account (FrameComposition.run strict) h (dispatch strict i job) (job.run strict h i) := by
  cases job with
  | callback fn kind arg =>
    exact Account.invoke (FrameComposition.implemented strict fn)
      ⟨kind,.object i,.object fn.id,arg⟩ SearchScripts.budget
  | search kind needle => exact Account.localStep (search_effect i kind needle h)

theorem dispatched {strict i work h c t} (log : Log) :
    (∃ seen, Runs (runtime strict) (dispatch strict i work) ⟨h,log⟩ c ⟨t,seen⟩) ↔
      Dispatch strict h i work (c,t) :=
  (dispatch_exact strict i work h log c t).trans dispatch_iff

theorem callback {strict i h c t log seen fn kind arg} :
    Runs (runtime strict) (dispatch strict i (.callback fn kind arg)) ⟨h,log⟩ c ⟨t,seen⟩ ↔
    ∃ tr, ArrayCallback.Executes (FrameScripts.ops strict fn) h
      ⟨kind,.object i,.object fn.id,arg⟩ tr ∧ tr.events.length ≤ SearchScripts.budget ∧
      Flow.Callback.Profile.Terminal.Segment (FrameScripts.ops strict fn) h
        ⟨kind,.object i,.object fn.id,arg⟩ tr ∧
      tr.result = c ∧ t = tr.heap ∧ seen = tr.events.reverse ++ log := by
  rw [dispatch,Flow.Callback.Entry.invoke_iff (FrameComposition.implemented strict fn)]
  constructor
  · rintro ⟨tr,exec,limit,rfl,eq⟩
    cases eq
    exact ⟨_,exec,limit,Flow.Callback.Profile.Terminal.segment exec,rfl,rfl,rfl⟩
  · rintro ⟨tr,exec,limit,_,rfl,rfl,rfl⟩
    exact ⟨tr,exec,limit,rfl,rfl⟩

theorem read_then {A B : Type} {p : Code A} {v : Option A} {h strict}
    {k : A → MachineCode B} {f : A → Option (B × Realm)}
    (read : Reads h p v)
    (then_ : ∀ a, Account (FrameComposition.run strict) h (k a) (f a)) :
    Account (FrameComposition.run strict) h ((includeHeap p).bind k) (v.bind f) := by
  unfold Reads at read
  cases v with
  | none =>
    intro log a t
    constructor
    · rintro ⟨_,path⟩
      obtain ⟨x,⟨u,events⟩,ran,_⟩ := Runs.bind_iff.mp path
      have eq := (Account.localStep (body := FrameComposition.run strict) read log x u).mp
        ⟨events,ran⟩
      cases eq
    · intro eq; cases eq
  | some x =>
    intro log a t
    constructor
    · rintro ⟨seen,path⟩
      obtain ⟨y,⟨u,events⟩,ran,later⟩ := Runs.bind_iff.mp path
      have eq := (Account.localStep (body := FrameComposition.run strict) read log y u).mp
        ⟨events,ran⟩
      cases eq
      exact (then_ x events a t).mp ⟨seen,later⟩
    · intro ok
      obtain ⟨events,ran⟩ := (Account.localStep (body := FrameComposition.run strict) read log x h).mpr rfl
      obtain ⟨seen,path⟩ := (then_ x events a t).mpr ok
      exact ⟨seen,ran.bind path⟩

def call (strict : Bool) (fs : Table) (m : ArgumentScripts.Frame) (which : Method) :
    MachineCode (Objects.Completion V) :=
  (includeHeap (resolve fs m which)).bind (dispatch strict m.id)

theorem called (strict fs m which h) :
    Account (FrameComposition.run strict) h (call strict fs m which) (which.run strict fs m h) :=
  read_then (resolves fs m which h) (fun job => dispatch_exact strict m.id job h)

theorem invocation {strict fs m which h c t} (log : Log) :
    (∃ seen, Runs (runtime strict) (call strict fs m which) ⟨h,log⟩ c ⟨t,seen⟩) ↔
    Invoked strict fs m h which (c,t) :=
  (called strict fs m which h log c t).trans invoke_iff

end JsProof.Test262.ForwardScripts.ForwardFlow

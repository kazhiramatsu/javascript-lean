import JModelAsyncWaitInput
import Test262ComputedCoerce
import FlowSeries

/-!
Property name evaluation and member installation act on separate stores.
The primitive returned by the hook determines the key used to update
the declaration heap. A failing hook cannot install a member.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ComputedHooks
open Test262 Test262.ComputedCoerce
open Flow.Linear (Code machine fetch)
open AsyncWaitInput (fetch_iff)
variable {keys : Keys} {frame : ComputedOrder.Frame} {e : Entry} {entries : List Entry}
    {s t : StatePair} {key : Objects.Key} {name : ComputedCoerce.Name}

def convert (keys : Keys) (name : ComputedCoerce.Name) : Code StatePair Objects.Key :=
  .read fun s =>
    fetch (evaluate keys s.hooks name) fun (k,next) =>
      .write ⟨next,s.object⟩ (.done k)

theorem convert_iff : Flow.Runs machine (convert keys name) s key t ↔
    evaluate keys s.hooks name = some (key,t.hooks) ∧ s.object = t.object := by
  rw [convert,Flow.Runs.read_iff,fetch_iff]
  constructor
  · rintro ⟨⟨k,next⟩,ran,more⟩
    obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp (Flow.Runs.write_iff.mp more)
    exact ⟨ran,rfl⟩
  · obtain ⟨a,b⟩ := t
    rintro ⟨ran,eq⟩
    change s.object = b at eq
    subst b
    exact ⟨(key,a),ran,Flow.Runs.write_iff.mpr .done⟩

def install (frame : ComputedOrder.Frame) (key : Objects.Key) (v : ComputedOrder.ValueDef) :
    Code StatePair Unit :=
  .read fun s =>
    fetch (frame.install s.object key v) fun h => .write ⟨s.hooks,h⟩ (.done ())

theorem install_iff {v} : Flow.Runs machine (install frame key v) s () t ↔
    frame.install s.object key v = some t.object ∧ s.hooks = t.hooks := by
  rw [install,Flow.Runs.read_iff,fetch_iff]
  constructor
  · rintro ⟨o,ran,more⟩
    obtain ⟨_,rfl⟩ := Flow.Runs.done_iff.mp (Flow.Runs.write_iff.mp more)
    exact ⟨ran,rfl⟩
  · obtain ⟨a,b⟩ := t
    rintro ⟨ran,eq⟩
    change s.hooks = a at eq
    subst a
    exact ⟨b,ran,Flow.Runs.write_iff.mpr .done⟩

def element (keys : Keys) (frame : ComputedOrder.Frame) (e : Entry) : Code StatePair Unit :=
  (convert keys e.name).bind fun k => install frame k e.value

theorem element_iff : Flow.Runs machine (element keys frame e) s () t ↔
    ComputedCoerce.Step keys frame s e t := by
  rw [element,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨k,u,first,last⟩
    obtain ⟨called,obj⟩ := convert_iff.mp first
    obtain ⟨stored,hooks⟩ := install_iff.mp last
    rw [hooks] at called
    rw [← obj] at stored
    exact ⟨k,called,stored⟩
  · rintro ⟨k,called,stored⟩
    exact ⟨k,⟨t.hooks,s.object⟩,convert_iff.mpr ⟨called,rfl⟩,install_iff.mpr ⟨stored,rfl⟩⟩

theorem sequence_iff :
    Flow.Runs machine (Flow.Series.compile (element keys frame) entries) s () t ↔
    ComputedAccess.Steps (ComputedCoerce.Step keys frame) s entries t := by
  induction entries generalizing s with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun h => h ▸ .done,fun h => by cases h; rfl⟩
  | cons e tail ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,a,b⟩
      exact .next (element_iff.mp a) (ih.mp b)
    · intro h
      cases h with
      | next a b => exact ⟨_,element_iff.mpr a,ih.mpr b⟩

theorem count_exact
    (run : Flow.Runs machine (Flow.Series.compile (element keys frame) entries) s () t) :
    t.hooks.extra.count = s.hooks.extra.count + count entries :=
  exactly_once (sequence_iff.mp run)

end JsProof.JSCert.Registered.ComputedHooks

import JModelAsyncWaitDirect
import Test262AsyncAtomicImmediate

/-!
Store returns the converted value, while its effect on the word uses
the typed cell width. Subsequent waits observe that word. Keep every
record, including the scalar used by Promise.all.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitElements
open Test262 Test262.AsyncAtomicImmediate
open AtomicImmediate (Environment fmt area admitted)
open Flow.Linear (Code machine insist fetch)
open AsyncWaitInput (guard_iff fetch_iff)
variable {env : Environment} {w u : Nat} {item : Item} {o : Observation}
  {xs : List Item} {events : List Observation}

def element (env : Environment) : Item → Code Nat Observation
  | .store x =>
    insist (admitted env.layout) <|
      fetch (AtomicCell.integer (fmt env.layout) x) fun n =>
        .read fun word =>
          let o := write env.layout word x n
          .write o.record.reply.word (.done o)
  | .wait q =>
    (AsyncWaitInput.read env q).bind fun r => .read fun word => .done (receive env.layout word r)

theorem element_iff : Flow.Runs machine (element env item) w o u ↔
    Evaluated env w item o ∧ u = o.record.reply.word := by
  constructor
  · intro h
    cases item with
    | store x =>
      rw [element,guard_iff,fetch_iff] at h
      obtain ⟨valid,_,conv,h⟩ := h
      rw [Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨.store valid conv,rfl⟩
    | wait q =>
      rw [element,Flow.Runs.bind_iff] at h
      obtain ⟨r,v,reply,endOfItem⟩ := h
      obtain ⟨response,rfl⟩ := AsyncWaitInput.read_iff.mp reply
      rw [Flow.Runs.read_iff,Flow.Runs.done_iff] at endOfItem
      obtain ⟨rfl,rfl⟩ := endOfItem
      exact ⟨.wait response,rfl⟩
  · rintro ⟨h,rfl⟩
    cases h with
    | store valid conv =>
      rw [element,guard_iff,fetch_iff]
      exact ⟨valid,_,conv,.read (.write .done)⟩
    | wait response =>
      rw [element,Flow.Runs.bind_iff]
      exact ⟨_,_,AsyncWaitInput.read_iff.mpr ⟨response,rfl⟩,.read .done⟩

def sample (env : Environment) : List Item → Code Nat (List Observation)
  | [] => .done []
  | x :: xs => (element env x).bind fun head =>
      (sample env xs).bind fun tail => .done (head :: tail)

theorem sample_iff : Flow.Runs machine (sample env xs) w events u ↔
    Gathered env w xs ⟨events,u⟩ := by
  induction xs generalizing w events with
  | nil =>
    rw [sample,Flow.Runs.done_iff]
    exact ⟨fun ⟨a,b⟩ => by cases a; cases b; exact .nil,fun h => by cases h; exact ⟨rfl,rfl⟩⟩
  | cons item xs ih =>
    rw [sample,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨head,next,one,more⟩
      obtain ⟨step,rfl⟩ := element_iff.mp one
      obtain ⟨tail,t,rest,done⟩ := Flow.Runs.bind_iff.mp more
      obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp done
      exact .cons step (ih.mp rest)
    · intro h
      cases h with
      | cons step rest =>
        exact ⟨_,_,element_iff.mpr ⟨step,rfl⟩,
          Flow.Runs.bind_iff.mpr ⟨_,_,ih.mpr rest,.done⟩⟩

theorem memory (h : Flow.Runs machine (sample env xs) 0 events u) (little : Bool) :
    ∃ bytes, AtomicCell.Serial (fmt env.layout) (area env.layout little)
      (events.map Observation.record) Objects.DataViews.zeros bytes ∧
      (area env.layout little).read bytes = u :=
  (sample_iff.mp h).memory little (Objects.DataViews.pack_zero (fun _ => rfl) _ _ _)

end JsProof.JSCert.Registered.AsyncWaitElements

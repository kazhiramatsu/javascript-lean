import JModelAsyncWaitInput
import Test262AtomicViews
import FlowSeries

/-!
A tracked address may be read only after the cache establishes a word.
A full store can start without a prior entry. A separate sample register
retains the result of an ordinary typed-array conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicViewCache
open Test262 Test262.AtomicViews
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open AtomicCell (transfer transfer_iff)
open Flow.Linear (Code machine fetch insist)
open AsyncWaitInput (fetch_iff guard_iff)
variable {e : Element} {ins : Instruction} {ops : List Instruction} {s t : Cache}

def step (e : Element) (ins : Instruction) : Code Cache Unit :=
  .read fun k =>
    match ins with
    | .sample x => fetch (transfer (format e) 0 (.write false x)) fun r =>
        .write {k with sample := some r.word} (.done ())
    | .shared i op claim =>
        insist (decide (i < 20)) <|
          fetch (k.input i op) fun before =>
            fetch (transfer (format e) before op) fun r =>
              insist (claim.check k (format e) r.result) <|
                .write {k with active := some (i,r.word)} (.done ())

theorem step_iff : Flow.Runs machine (step e ins) s () t ↔ Updated e s ins t := by
  rw [step,Flow.Runs.read_iff]
  cases ins with
  | sample x =>
    rw [fetch_iff]
    constructor
    · rintro ⟨r,called,tail⟩
      obtain ⟨_,rfl⟩ := Flow.Runs.done_iff.mp (Flow.Runs.write_iff.mp tail)
      exact .sample (transfer_iff.mp called)
    · intro u
      cases u with
      | sample called => exact ⟨_,transfer_iff.mpr called,.write .done⟩
  | shared i op claim =>
    rw [guard_iff,fetch_iff]
    constructor
    · rintro ⟨index,prior,known,body⟩
      obtain ⟨r,called,next⟩ := fetch_iff.mp body
      obtain ⟨valid,tail⟩ := guard_iff.mp next
      obtain ⟨_,rfl⟩ := Flow.Runs.done_iff.mp (Flow.Runs.write_iff.mp tail)
      exact .shared (of_decide_eq_true index) known (transfer_iff.mp called) valid
    · intro u
      cases u with
      | shared index known called valid =>
        exact ⟨decide_eq_true index,_,known,fetch_iff.mpr ⟨_,transfer_iff.mpr called,
          guard_iff.mpr ⟨valid,.write .done⟩⟩⟩

theorem program_iff : Flow.Runs machine (Flow.Series.compile (step e) ops) s () t ↔
    Executed e s ops t := by
  induction ops generalizing s with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun h => h ▸ .nil,fun h => by cases h; rfl⟩
  | cons i rest ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,a,b⟩
      exact .cons (step_iff.mp a) (ih.mp b)
    · intro h
      cases h with
      | cons a b => exact ⟨_,step_iff.mpr a,ih.mpr b⟩

end JsProof.JSCert.Registered.AtomicViewCache

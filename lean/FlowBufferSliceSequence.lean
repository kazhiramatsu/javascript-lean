import FlowBufferSliceCall

/-!
Every successful call threads a fresh destination and the exact
updated image to the next. Splitting the trial sequence preserves
both state components and the entire hit sequence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferSliceComposition
open Values Objects Objects.Buffers Objects.Buffers.Slice Flow.Linear BufferSlice
open BufferSpeciesComposition (Memory Bytes transfer transfer_iff projected projected_iff)
open DataViewFlow (Trace)
variable {p : BufferSlice.Program} {h t u : Slice.Store} {bytes after : Bytes}
  {s strict : Bool} {n : Nat} {w : Window} {trial : Trial} {hit : Hit} {results : Record}
  {xs ys : List Trial} {log : List Hit}


def calls (s : Bool) (n : Nat) := Flow.Events.compile (call s n)

def copiedAll : List Hit → Bytes → Bytes
  | [],d => d
  | x::xs,d => copiedAll xs (copyBytes x d)

theorem append :
    Trace (calls s n (xs ++ ys)) (h,bytes) log (t,after) ↔
    ∃ a mid b, Trace (calls s n xs) (h,bytes) a mid ∧
      Trace (calls s n ys) mid b (t,after) ∧ log = a ++ b :=
  Flow.Events.trace_append

theorem sound (done : Trace (calls s n xs) (h,bytes) log (t,after)) :
    BufferSlice.Calls s n xs h (log,t) ∧ after = copiedAll log bytes := by
  rw [Trace,calls,Flow.VM.execution_iff] at done
  induction xs generalizing h bytes log with
  | nil => cases done;exact ⟨.nil,rfl⟩
  | cons x xs ih =>
    obtain ⟨hit,⟨u,d⟩,rest,first,last,rfl⟩ := Flow.Events.cons.mp done
    obtain ⟨ok,rfl⟩ := call_iff.mp (Flow.VM.execution_iff.mpr first)
    obtain ⟨tail,same⟩ := ih last
    exact ⟨.cons ok tail,same⟩

theorem complete {out : List Hit × Store} (done : BufferSlice.Calls s n xs h out) (bytes : Bytes) :
    Trace (calls s n xs) (h,bytes) out.1 (out.2,copiedAll out.1 bytes) := by
  rw [Trace,Flow.VM.execution_iff,calls]
  induction done generalizing bytes with
  | nil => exact .done
  | cons first _ ih =>
    exact Flow.Events.cons.mpr ⟨_,_,_,Flow.VM.execution_iff.mp (call_iff.mpr ⟨first,rfl⟩),ih _,rfl⟩

theorem calls_iff :
    Trace (calls s n xs) (h,bytes) log (t,after) ↔
    BufferSlice.Calls s n xs h (log,t) ∧ after = copiedAll log bytes :=
  ⟨sound,fun ⟨ok,eq⟩ => eq.symm ▸ complete ok bytes⟩

theorem fresh (done : Trace (calls s n xs) (h,bytes) log (t,after))
    {more : List Object} (origin : h = extended more) :
    Fresh h.nodes.length log := (sound done).1.fresh origin

theorem projected_calls {history : List Hit × Store} :
    Sample.Seen (projected (calls s n xs) initial DataViews.zeros) history ↔
      BufferSlice.Calls s n xs initial history := by
  obtain ⟨log,t⟩ := history
  rw [projected_iff]
  exact ⟨fun ⟨_,done⟩ => (sound done).1,fun done => ⟨_,complete done _⟩⟩

end JsProof.Test262.BufferSliceComposition

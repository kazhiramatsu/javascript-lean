import FlowTypedCallbackTrace
import FlowProfileScan

/-! Execution through indexed property keys for an arbitrary typed
callback plan. This compares with the original key-based scanner even
for lengths beyond its direct-index lemma's precondition. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback.Typed
open Objects.ArrayCallback (Trail)
open Observation (exit same_exit)
variable {S F : Type} {body : Entry.Body S F} {fn : F} {q : Method S}
  {h : Profile.Store S} {out : Trail S}

def keys (fn : F) (q : Method S) : Entry.Code S F Reply :=
  Entry.inside fn (Algorithm.scan (Profile.hooks q.loop.ops) (view q.loop)
    q.loop.begin 0 q.length)

def KeyTrace (body : Entry.Body S F) (fn : F) (q : Method S) (h : Profile.Store S) (out : Trail S) :=
  VM.Trace (Entry.machine body).expand (VM.start (keys fn q) ⟨h,[]⟩)
    (VM.start (.done (exit id out.result)) ⟨out.heap,out.events.reverse⟩)

theorem keys_iff (ok : Entry.Implements body fn q.loop.ops) :
    KeyTrace body fn q h out ↔ q.run h = some out := by
  rw [KeyTrace,keys,Entry.trace_iff ok,VM.execution_iff]
  change Runs (Profile.machine q.loop.ops) _ _ _ _ ↔ _
  rw [(Profile.scan q.loop h [] q.loop.begin 0 q.length (Nat.zero_add _)).runs_iff]
  constructor
  · rintro ⟨other,exec,eq⟩
    have val := congrArg Prod.fst eq
    have state := congrArg Prod.snd eq
    dsimp only [Profile.finish] at val state
    rw [List.append_nil] at state
    cases equal (same_exit val) state
    exact exec
  · intro exec
    exact ⟨out,exec,by rw [Profile.finish,List.append_nil]⟩

end JsProof.Flow.Callback.Typed

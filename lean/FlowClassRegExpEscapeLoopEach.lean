import FlowClassRegExpEscapeLoopArgument

/-! Identify the event log without comparing it against an oracle during
    execution. Both the exact sequence and the unchanged heap follow
    from the dense forEach rules. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpEscapeLoop.LoopFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (Code effect sequence machine expectTrue Confirms isolate fetch insist)
open StringScripts (World State proto getter)
open StringScripts.StringFlow (V fire fires allocate)
open RegExpEscape (Escaped escapeRefs Env)
open RegExpEscape.EscapeFlow (normal normal_iff)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Objects.ArrayCallback

def history (xs : List V) : Flow.Callback.Profile.State StringScripts.State :=
  ⟨running xs,(Dense.events 16 17 0 xs).reverse⟩

theorem event_trace {q} {xs : List V} {final out} (fits : xs.length ≤ Arrays.maxLength) :
    Runs machine (each q xs.length) ⟨running xs,[]⟩ out final ↔
      RegExpEscapeLoop.Trace q xs ∧ out = .normal .undef ∧ final = history xs := by
  rw [calls_iff]
  constructor
  · rintro ⟨tr,exec,_,answer,after⟩
    obtain ⟨_,rfl⟩ := Flow.DenseCallback.required (layout fits).contents fits exec
    rw [List.append_nil] at after
    exact ⟨exec,answer.symm,after⟩
  rintro ⟨exec,rfl,rfl⟩
  refine ⟨_,exec,Nat.le_of_eq (Dense.count ..),rfl,?_⟩
  rw [List.append_nil]
  rfl

def execute (q : Probe) (xs : List V) : Code World Unit := .read fun h =>
  (isolate (Flow.Callback.Profile.State.mk h []) (each q xs.length)).bind fun result =>
    match result.1 with
    | .normal (.primitive .undef) => .write result.2.heap (.done ())
    | _ => .blocked "abrupt or non-undefined callback result"

theorem executed {q} {xs : List V} {t} (fits : xs.length ≤ Arrays.maxLength) :
    Runs machine (execute q xs) (running xs) () t ↔
      RegExpEscapeLoop.Trace q xs ∧ t = running xs := by
  rw [execute,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨⟨out,final⟩,_,ran,done⟩
    obtain ⟨loop,rfl⟩ := Flow.Linear.isolate_iff.mp ran
    obtain ⟨visit,rfl,rfl⟩ := (event_trace fits).mp loop
    cases Runs.write_iff.mp done
    exact ⟨visit,rfl⟩
  rintro ⟨trace,rfl⟩
  exact ⟨_,_,Flow.Linear.isolate_iff.mpr
    ⟨(event_trace fits).mpr ⟨trace,rfl,rfl⟩,rfl⟩,Runs.write_iff.mpr .done⟩

theorem verified_fields {q parts} (fits : (entries parts).length ≤ Arrays.maxLength)
    (done : RegExpEscapeLoop.Trace q (entries parts)) :
    UnitChecks q (running (entries parts)) parts :=
  checks _ (Flow.DenseCallback.required (layout fits).contents fits done).1

end JsProof.Test262.RegExpEscapeLoop.LoopFlow

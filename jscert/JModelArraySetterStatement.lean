import JModelArraySetterExpect

/-! All statements share one heap and registry. Only installing a pair
can add a registry entry. Every other command embeds its operation
under the existing registry without restoring the old heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySetterVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence insist runs_iff effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Test262.SetterScripts (V Realm Registry Machine State)
open Test262.SearchEffects.HookFlow (Code ResultCode)
variable {entries : Registry} {h t u : Realm} {i : ObjectId} {k : Key} {v : V}
open SetterScripts (Expect Scalar Intrinsic)
open CallbackScripts (Table)
open Flow.Linear.Gate (allow found)
variable {m z : SetterScripts.Machine} {fs : Table}

open SetterScripts (Statement)

def heapCell : Flow.Linear.Cell SetterScripts.Machine Realm where
  get m := m.heap
  put m h := {m with heap := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def command (fs : Table) : Statement → Step
  | .ordinary source => heapCell.embed (localStep fs source)
  | .define p => install p
  | .method p => heapCell.embed (method p)
  | .expose name k b => heapCell.embed (expose name k b)
  | .observe c want => .read fun m =>
      heapCell.embed ((observed m.entries fs c).bind fun out => observe out want)
  | .readArray k neg expected => .read fun m =>
      heapCell.embed (matchNormal (load m.entries ArrayScripts.arrayCtor k) neg expected)
  | .search c neg expected => heapCell.embed (matchNormal (SearchEffects.HookFlow.call c) neg expected)

theorem under_registry {p : Code Unit} {result : Option Realm}
    (ok : effect p m.heap = result.map receipt) :
    effect (heapCell.embed p) m =
      (do let t ← result
          return {m with heap := t}).map receipt := by
  rw [Flow.Linear.Cell.embedded]
  change (effect p m.heap).map _ = _
  rw [ok]
  cases result <;> rfl

theorem receive {p : ResultCode V} {result : Option (Outcome SetterScripts.State V)}
    (ok : effect p m.heap = result) (want : Expect) :
    effect (heapCell.embed (p.bind fun out => observe out want)) m =
      (do let (out,t) ← result
          return {m with heap := ← want.finish t out}).map receipt := by
  rw [Flow.Linear.Cell.embedded]
  change (effect _ m.heap).map _ = _
  rw [sequence,ok]
  cases result with
  | none => rfl
  | some pair =>
    obtain ⟨out,t⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [observe_effect]
    cases want.finish t out <;> rfl

theorem matched {p : ResultCode V} {result : Option (Outcome SetterScripts.State V)}
    (ok : effect p m.heap = result) (neg expected) :
    effect (heapCell.embed (matchNormal p neg expected)) m =
      (do let (.normal x,t) ← result | none
          return {m with heap := ← SetterScripts.compare x t neg expected}).map receipt := by
  rw [under_registry (m:=m) (match_effect ok neg expected)]
  cases result with
  | none => rfl
  | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

theorem command_effect (fs s m) :
    effect (command fs s) m = (SetterScripts.step fs m s).map receipt := by
  cases s with
  | ordinary source => exact under_registry (m:=m) (local_effect fs source m.heap)
  | define p => exact install_effect p m
  | method p => exact under_registry (m:=m) (method_effect p m.heap)
  | expose name k b => exact under_registry (m:=m) (expose_effect name k b m.heap)
  | observe c want =>
    rw [command,effect,SetterScripts.step]
    exact receive (m:=m) (call_effect (models m.entries fs) c m.heap) want
  | readArray k neg v =>
    rw [command,effect,SetterScripts.step]
    exact matched (m:=m) (load_effect m.entries ArrayScripts.arrayCtor k m.heap) neg v
  | search c neg v => exact matched (m:=m) (SearchEffects.HookFlow.call_effect c m.heap) neg v

theorem statement {s} : Runs machine (command fs s) m () z ↔ SetterScripts.Performs fs m s z := by
  rw [runs_iff,command_effect,← SetterScripts.step_iff]
  cases SetterScripts.step fs m s <;> constructor <;> intro eq <;> cases eq <;> rfl

end JsProof.JSCert.Registered.ArraySetterVM

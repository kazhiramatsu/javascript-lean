import FlowClassRegExpFlagTable
import FlowClassStringFlagGetter
import FlowClassRegExpContextRun
import Test262RegexpFlagAccess

/-! The descriptor snapshot is private to each extraction. The getter
    then receives the original value without boxing. The result agrees
    for every interpretation of each receiver class. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlagAccess.AccessFlow
open Objects
open Values (Datum Text)
open Flow.Linear (machine effect sequence isolate isolate_eq Cell insist expectTrue Confirms)
open StringFlags (Scope Realm Literal prototype origin create reading)
open StringFlags.FlagFlow (handler handles)
open StringScripts (World)
open StringScripts.StringFlow (V)
open RegExpFlags (Flag)
open RegexpFlagProperty (Site)
open RegexpFlagProperty.FlagFlow (capture capture_iff)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)

def forward (f : Flag) (scope : Scope) (v : V) : Flow.Linear.Code World (Objects.Completion V) :=
  (isolate (Site.flag f).initial (capture (.flag f))).bind fun
  | ((_,.object id),_) => handler scope id v []
  | _ => .blocked "missing getter"

theorem forward_effect (f scope v h) :
    effect (forward f scope v) h = some (StringFlags.getter scope (reading f) v [] h) := by
  have observed := Flow.Linear.runs_iff.mp ((capture_iff (.flag f)).mpr ⟨rfl,rfl⟩)
  rw [forward,sequence,isolate_eq,observed]
  exact Flow.Linear.effect_of_implements (handles scope (reading f) v []) h

theorem forwarded_iff {f} {x : Receiver} {expected} :
    (∀ scope v, x.Denotes (StringFlags.original scope) v → ∀ h,
      Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (forward f scope v) h)
        (Flow.VM.start (.done expected) h)) ↔ Forwarded f x expected := by
  constructor
  · intro traces scope v valid h
    have run := Flow.Linear.trace_iff.mp (traces scope v valid h)
    rw [forward_effect] at run
    exact Option.some.inj run
  intro all scope v valid h
  rw [Flow.Linear.trace_iff,forward_effect,all scope v valid h]

def sample : Receiver → V
  | .primitive d => .primitive d
  | .symbol => .symbol 0
  | .prototype => .object prototype
  | .other _ => .object 36

theorem denotes (x : Receiver) : x.Denotes (StringFlags.original {}) (sample x) := by
  cases x with
  | primitive d => rfl
  | symbol => exact ⟨0,rfl⟩
  | prototype => exact ⟨rfl,rfl⟩
  | other _ => exact ⟨36,rfl,by decide,rfl⟩

def borrowed (f : Flag) (x : Receiver) (expected : Objects.Completion V) : Plan Unit :=
  (heapCell.embed (forward f {} (sample x))).bind fun result =>
    expectTrue (decide (result = expected))

theorem borrowed_iff {f x expected r t} :
    Flow.Runs machine (borrowed f x expected) r () t ↔
      Extracted f ∧ (∃ v, x.Denotes (fun _ => none) v) ∧ Forwarded f x expected ∧ t = r := by
  rw [Flow.Linear.runs_iff,borrowed,sequence,Cell.embedded,forward_effect,
    forwarded f x _ _ (denotes x),Option.map_some,Cell.untouched]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [← Flow.Linear.runs_iff,(Confirms.test _ _).run,decide_eq_true_iff]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨extracted f,realized x,forwarded f x,rfl⟩
  rintro ⟨_,_,all,rfl⟩
  have pair := (forwarded f x {} _ (denotes x) StringFlags.initial.heap).symm.trans (all {} _ (denotes x) StringFlags.initial.heap)
  exact ⟨congrArg Prod.fst pair,rfl⟩

end JsProof.Test262.RegexpFlagAccess.AccessFlow

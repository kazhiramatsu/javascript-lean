import JModelGeneratorInvocation
import Test262GeneratorCapture

/-!
Capture the non-mapped arguments object while instantiating parameters.
Only after that write may a hoisted function or lexical binding shadow
arguments. Inspect the saved identity and length in the final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.CaptureArguments
open Flow.Linear AsyncMachine Test262
open GeneratorMeta (V)
open GeneratorCapture (Shadow ArgumentsCase needed)
open GeneratorCapture.Captured (World begin copy shadow instantiate runBody Preserved answer Checks)

def setup (k : Shadow) : Code World Unit :=
  insist (needed false false true (decide (k = .hoisted)) (decide (k = .lexical))) <|
  (emit fun h => h.allocate (Objects.Arguments.visible 0 [])).bind fun i =>
  (AsyncMachine.modify fun h => copy h (.object i)).bind fun _ =>
  emit fun h => ((),shadow h k)

theorem prepared {k : Shadow} {s : World} :
    Ends (setup k) begin () s ↔ instantiate k = some s := by
  let saved := GeneratorCapture.Captured.provide []
  rw [setup,AsyncMachine.checked,GeneratorCapture.expression_wins,and_iff_right rfl]
  rw [relation,runs_iff,sequence,emit_effect]
  change (some saved >>= fun p =>
    effect ((AsyncMachine.modify fun h => copy h (.object p.1)).bind
      fun _ => emit fun h => ((),shadow h k)) p.2) = some ((),s) ↔
    (copy saved.2 (.object saved.1) >>= fun h => some (shadow h k)) = some s
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [sequence,AsyncMachine.modify,effect,Flow.Linear.lookup]
  cases copy saved.2 (.object saved.1) with
  | none => constructor <;> intro h <;> cases h
  | some u =>
    dsimp only [Option.bind_eq_bind,Option.bind,effect]
    rw [emit_effect]
    constructor <;> intro h <;> cases h <;> rfl

def enter (p : ArgumentsCase) : Code World Unit :=
  (setup p.localName).bind fun _ => GeneratorInvocation.invoke p.generator runBody

theorem entered {p : ArgumentsCase} {u : World} :
    Ends (enter p) begin () u ↔
    ∃ h, instantiate p.localName = some h ∧ GeneratorEnter.Ran runBody h p.generator u := by
  rw [enter,AsyncMachine.bind]
  constructor
  · rintro ⟨⟨⟩,_,init,resume⟩
    exact ⟨_,prepared.mp init,GeneratorInvocation.invoked.mp resume⟩
  · rintro ⟨_,init,resume⟩
    exact ⟨(),_,prepared.mpr init,GeneratorInvocation.invoked.mpr resume⟩

theorem preserved {p : ArgumentsCase} {u : World} (run : Ends (enter p) begin () u) :
    Preserved p.localName u := by
  obtain ⟨h,start,resume⟩ := entered.mp run
  have actual := GeneratorInvocation.result.mp (GeneratorInvocation.invoked.mpr resume)
  obtain ⟨v,evaluated,keep⟩ := GeneratorCapture.Captured.retained p.generator p.localName
  rw [GeneratorCapture.Captured.run,start,Option.bind_eq_bind,Option.bind_some,actual] at evaluated
  cases evaluated
  exact keep

def session (p : ArgumentsCase) : Code World (V × V) :=
  (enter p).bind fun _ => AsyncMachine.observe GeneratorCapture.Captured.observe

theorem checks {p : ArgumentsCase} :
    (∃ u, Ends (session p) begin (answer p) u) ↔ Checks p := by
  constructor
  · rintro ⟨u,ok⟩
    obtain ⟨⟨⟩,_,enter,inspect⟩ := AsyncMachine.bind.mp ok
    obtain ⟨h,start,resume⟩ := entered.mp enter
    exact ⟨h,_,start,resume,preserved enter,(observe_iff.mp inspect).1⟩
  · rintro ⟨_,_,init,run,_,seen⟩
    exact ⟨_,AsyncMachine.bind.mpr
      ⟨(),_,entered.mpr ⟨_,init,run⟩,observe_iff.mpr ⟨seen,rfl⟩⟩⟩

end JsProof.JSCert.Registered.CaptureArguments

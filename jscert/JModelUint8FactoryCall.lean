import JModelUint8DecodeFile
import JModelUint8HexFile
import Test262Uint8Factory

/-!
Use the actual Hex or Base64 VM on a separate fresh call log.
On success allocate a view and its buffer. Malformed data allocates
an exception object. In neither branch is a derived constructor called.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8FactoryCall
open Test262 Objects Objects.Uint8Text Test262.Uint8Store
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Values (Text)
open Test262.Uint8Factory
open Uint8Guard (key)
variable {m : Uint8Factory.Format} {r : Objects.Value} {input : Text}
  {h t : World} {out : Output} {v : Objects.Completion Objects.Value}

def codec (m : Uint8Factory.Format) (r : Objects.Value) (input : Text) : Code Uint8Suite.Log Output :=
  if Uint8Guard.accepts m.method (fun _ => none) r (.primitive (.text input)) then
    match m with
    | .hex => Uint8HexFile.program (.fromHex input)
    | .base64 => Uint8DecodeFile.program ⟨none,input,none,[]⟩
  else .blocked "invalid call"

theorem codec_eq :
    effect (codec m r input) [] = (Uint8Factory.invoke m r input).map (fun x => (x,[])) := by
  cases m with
  | hex => exact Uint8HexFile.program_eq (.fromHex input) []
  | base64 => exact Uint8DecodeFile.program_eq ⟨none,input,none,[]⟩ []

theorem codec_iff : Ends (codec m r input) [] out [] ↔ Factory m input out := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,codec_eq,← invoke_iff (receiver := r)]
  cases Uint8Factory.invoke m r input with
  | none => exact ⟨fun h => (by cases h),fun h => by cases h⟩
  | some data =>
    rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]
    exact ⟨And.left,fun e => ⟨e,rfl⟩⟩

def publish : Output → Code World (Objects.Completion Objects.Value)
  | .fresh xs => Flow.Linear.emit fun h => (.normal (.object h.nodes.length),make h xs)
  | .syntax none => Flow.Linear.emit fun h =>
    let (a,t) := h.allocate {}
    (.throwValue (.object a),t)
  | _ => .blocked "not a factory output"

def run (m : Uint8Factory.Format) (r : Objects.Value) (input : Text) :
    Code World (Objects.Completion Objects.Value) :=
  (Uint8DecodeEntry.separate [] (codec m r input)).bind fun result => publish result.1

theorem run_eq : effect (run m r input) h = dispatch m r input h := by
  rw [run,Flow.Linear.sequence,Uint8DecodeEntry.separate_eq,codec_eq,dispatch]
  cases Uint8Factory.invoke m r input with
  | none => rfl
  | some output =>
    cases output with
    | «syntax» target => cases target <;> rfl
    | _ => rfl

theorem called : Ends (run m r input) h v t ↔ dispatch m r input h = some (v,t) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,run_eq]

theorem independent (a b : Objects.Value) :
    Ends (run m a input) h v t ↔ Ends (run m b input) h v t := by
  rw [called,called,receiver_irrelevant m input a b h]

theorem skipped (ran : Ends (run m r input) h v t) :
    t.extra.constructed = h.extra.constructed :=
  unchanged (called.mp ran)

end JsProof.JSCert.Registered.Uint8FactoryCall

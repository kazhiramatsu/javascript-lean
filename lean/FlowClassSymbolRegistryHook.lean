import FlowClassSymbolRealmRead
import FlowClassInspectThen
import FlowClassToPrimitiveExotic
import FlowClassLinearFallback
import Test262SymbolRegistry
import Test262SymbolRegistryRealm

/-! The callable comes from an actual read in its own realm. Custom
    conversion executes the absent @@toPrimitive lookup and toString call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 13000
namespace JsProof.Test262.SymbolRegistryScript.RegistryFlow
open Values (Text)
open Symbols
open BigIntMethod (Origin Visits)
open BoxedMethod.MethodFlow (fire dispatches)
open Flow.Linear (effect sequence fetch insist machine isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

abbrev Code := Flow.Linear.Code State
abbrev Result := Except Fault V

def quiet : Objects.Calls Unit := fun _ _ _ h => (.typeError,h)

def member : Option Method → SymbolRealm.Member
  | none => .ctor
  | some m => .method m

def callee (r : Origin) (m : Option Method) : Code Objects.Value :=
  (isolate world (SymbolRealm.RealmFlow.member r quiet (member m))).bind fun p => .done p.1

theorem callee_effect (r m s) : effect (callee r m) s = some ((member m).value r,s) := by
  rw [callee,sequence,Flow.Linear.isolate_eq,SymbolRealm.RealmFlow.member_effect]
  rfl

def hooks (h : Hook) : Flow.Coercion.Methods Unit Empty Empty where
  get i k := Flow.OrdinaryAccess.get (fire quiet) i k (.object i) 1
  callable := (operations h).callable
  call f x xs := Flow.ObjectEffect.lift fun s => (operations h).call s f x xs

theorem models (h) : Flow.Coercion.Models machine (hooks h) (operations h) :=
  ⟨fun i k => Flow.OrdinaryAccess.get_iff (dispatches quiet) i k (.object i) 1,
    fun _ _ => rfl,fun _ _ _ => Flow.ObjectEffect.atomic _⟩

def convert (h : Hook) :=
  Flow.Coercion.run (hooks h) Constant.toPrimitive.id (some .string) (.object 0)

theorem convert_effect (h) :
    effect (convert h) holder = some (h.result,holder) :=
  Flow.Linear.runs_iff.mp ((Flow.Coercion.converts (models h)).mpr (hook_result h))

def text (r : Origin) : V → Code (Except Fault Text)
  | .custom h => (isolate holder (convert h)).bind fun
    | (.normal (.primitive (.text t)),_) => .done (.ok t)
    | (.throwValue (.object 2),_) => .done (.error .harness)
    | _ => .blocked "unexpected conversion result"
  | x => fetch (stringify r x) .done

theorem text_read (r x s) : Reads s (text r x) (stringify r x) := by
  cases x with
  | custom h =>
    unfold Reads
    rw [text,sequence,Flow.Linear.isolate_eq,convert_effect]
    cases h <;> rfl
  | _ => first | rfl | exact Reads.take _

end JsProof.Test262.SymbolRegistryScript.RegistryFlow

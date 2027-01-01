import FlowClassToPrimitiveExotic
import FlowClassDescriptorDefine
import ObjectReflectRules

/-! ToPropertyKey uses the string hint. A Symbol stays a Symbol.
    An abrupt coercion bypasses rendering and keeps its final heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Flow.Reflected
open Objects (Heap Key ObjectId SymbolId Calls Outcome)
open Objects.Reflection (Action Method Ops)
open Effect (Implements)
open ObjectEffect (Code next chain)
open OrdinaryAccess (Dispatcher Dispatches)
variable {S Q R : Type} {sys : System (Heap S) Q R}

open Objects.Conversion
open Objects.Conversion.StringKey (Render)

def renderKey (render : Render) (v : Objects.Value) : Code S Q R Key :=
  match StringKey.key render v with
  | some k => .done (.normal k)
  | none => .blocked "unsupported property key"

theorem render_iff (render v) :
    Implements sys (renderKey render v)
      (fun h => (StringKey.key render v).map fun k => (.normal k,h)) := by
  intro h out t
  rw [renderKey]
  cases StringKey.key render v with
  | none => exact Implements.blocked _
  | some k => exact Implements.done _

def key (m : Coercion.Methods S Q R) (sym : SymbolId) (render : Render)
    (v : Objects.Value) : Code S Q R Key :=
  next (Coercion.run m sym (some .string) v) (renderKey render)

theorem key_iff {m : Coercion.Methods S Q R} {ops : Objects.Conversion.Operations S}
    (ok : Coercion.Models sys m ops) (sym render v) :
    Implements sys (key m sym render v)
      (fun h => StringKey.run render ops sym h v) := by
  intro h out t
  rw [key,chain (Coercion.run_iff ok ..) (render_iff render)]
  dsimp only [Objects.Compound.chain,StringKey.run]
  cases Objects.Conversion.Exotic.run ops sym h (some .string) v with
  | none => rfl
  | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

def fields (hooks : Objects.Properties.Hooks S) (fire : Dispatcher S Q R) (v : Objects.Value) :
    Code S Q R Objects.Properties.Fields :=
  .read fun s => DescriptorEffect.descriptor hooks fire s.nodes.length v

theorem fields_iff {hooks : Objects.Properties.Hooks S} {fire : Dispatcher S Q R}
    (ok : Dispatches sys fire hooks.call) (v) :
    Implements sys (fields hooks fire v)
      (fun h => Objects.Properties.toDescriptor hooks h h.nodes.length v) := by
  intro h out t
  rw [fields,Runs.read_iff]
  exact DescriptorEffect.descriptor_iff ok _ _

end JsProof.Flow.Reflected

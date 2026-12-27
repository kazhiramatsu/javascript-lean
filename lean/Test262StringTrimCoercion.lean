import Test262StringTrimReceiver
import Test262StringTrimHook

/-! Route the actual toString method to its ordinary error algorithm
or the arguments brand test. Only the allocated arguments object
carries the [[ParameterMap]] slot, which may itself be undefined. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringTrimTypes
open Objects
open Values (Text)
open StringScripts (State World getter)

def tags (source : Source) (i : ObjectId) : Tagging.Operations State :=
  {StringMutation.tags with slots := fun _ j => {arguments := source.arguments && j == i}}

def invoke (source : Source) (i : ObjectId) (h : World) (fn recv : Objects.Value)
    (xs : List Objects.Value) :=
  match fn with
  | .object 41 => ErrorText.invoke StringCalls.ops getter h recv
  | .object 3 => Tagging.run (tags source i) h recv
  | _ => StringCalls.call h fn recv xs

def ops (source : Source) (i : ObjectId) : Strings.Ops State :=
  {StringCalls.ops with
   conversion.callable := fun h fn => decide (fn = .object 41) || StringScripts.callable h fn
   conversion.call := invoke source i}

def Source.method : Source → ObjectId
  | .args _ => 3
  | .error _ => 41

def Called (source : Source) (h : World) (i : ObjectId) (s : Text) (t : World) : Prop :=
  let out : Outcome State Objects.Value := (.normal (.primitive (.text s)),t)
  match source with
  | .args _ => Tagging.Describes (tags source i) h (.object i) out
  | .error _ => ErrorText.Invoked StringCalls.ops getter h (.object i) out

theorem called {source : Source}
    (step : StringTrim.Dispatched (ops source i) h i source.method s t) :
    ∃ u v, Get getter h i StringScripts.primitiveKey (.object i) 3 (.normal .undef,u) ∧
      Get getter u i Conversion.toStringKey (.object i) 3 (.normal (.object source.method),v) ∧
      Called source v i s t := by
  obtain ⟨u,v,no,hit,_,call,_⟩ := step
  refine ⟨u,v,get_iff.mpr no,get_iff.mpr hit,?_⟩
  cases source with
  | args xs => exact Tagging.sound call
  | error m => exact ErrorText.invoke_iff.mp call

end JsProof.Test262.StringTrimTypes

import Test262StringReplaceConstructCall

/-! Connect the arguments object to the callback positions obtained
by String.prototype.replace. Normal returns must complete ToString. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceConstruct
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open Strings.Replacement (dispatch Dispatched)

def invoke (ed : Strings.Protocol.Edition) (h : World) (x : Invocation) := dispatch ed x.ops x.request h

def Invoked (ed : Strings.Protocol.Edition) (h : World) (x : Invocation)
    (out : Strings.Functional.Trace State) := Dispatched ed x.ops x.request h out

theorem invoked {x : Invocation} (ok : invoke ed h x = some out) :
    Invoked ed h x out := Strings.Replacement.dispatch_iff.mp ok

theorem callbacks {x : Invocation} (ok : Invoked ed h x out)
    (done : out.result = .normal result) :
    ∃ u s t p w, Strings.Protocol.Executed ed x.ops x.request.input h (.normal none,u) ∧
      Strings.Coerced x.ops.strings u x.base .string StringScripts.codec.asText (.normal s,t) ∧
      Strings.Coerced x.ops.strings t x.query .string StringScripts.codec.asText (.normal p,w) ∧
      Strings.Replacement.Matches s p .once 0 out.attempted ∧
      Strings.Functional.Prior x.ops.strings ⟨.object x.fn,s,p⟩ w out.attempted out.heap ∧
      Text.Representable result := by
  obtain ⟨u,hook,coerce⟩ := ok
  cases coerce with
  | thrown | typeError => cases done
  | value a rest =>
    cases rest with
    | thrown | typeError => cases done
    | value b sel =>
      change Strings.Replacement.Selected x.ops.strings .once (.object x.fn) _ _ _ out at sel
      have active (w : World) : x.ops.strings.conversion.callable w (.object x.fn) = true :=
        StringCallback.callable _ _ w
      rw [Strings.Replacement.Selected,active,ite_eq_left rfl] at sel
      exact ⟨_,_,_,_,_,hook,a,b,sel.complete done⟩

theorem offset (x : Invocation) (shape : x.code = .offset k)
    (ok : Strings.Functional.Applied x.ops.strings ⟨.object x.fn,s,m⟩ h i (.normal v,u)) :
    ∃ r t, Exact (.primitive (.number (.ofNat i))) k r ∧
      Strings.Coerced x.ops.strings t (.primitive (.number r)) .string
        StringScripts.codec.asText (.normal v,u) := by
  obtain ⟨a,t,invoked,cast⟩ := Strings.Functional.normal ok
  have actual := called x invoked
  rw [shape,StringReplacePlain.parameters] at actual
  obtain ⟨_,_,sum,done⟩ := actual.addition
  cases done
  exact ⟨_,_,sum,cast⟩

end JsProof.Test262.StringReplaceConstruct

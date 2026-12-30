import Test262StringReplacePlainPrepare

/-! Execute both protocols. The earlier primitive lookup can create
a transient wrapper. Compare completion values and positions while
keeping the two heaps distinct. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplacePlain
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open Strings.Replacement (Request dispatch Dispatched)

def Invocation.request (x : Invocation) : Request :=
  ⟨.once,x.self,x.pattern,x.item.value⟩

def invoke (ed : Strings.Protocol.Edition) (x : Invocation) (h : World) :=
  dispatch ed x.item.ops x.request h

def Invoked (ed : Strings.Protocol.Edition) (x : Invocation) (h : World)
    (out : Strings.Functional.Trace State) :=
  Dispatched ed x.item.ops x.request h out

theorem invoked (ok : invoke ed x h = some out) : Invoked ed x h out :=
  Strings.Replacement.dispatch_iff.mp ok

theorem called (ok : Invoked ed ⟨v,q,.closure fn b⟩ h out)
    (done : out.result = .normal result) :
    ∃ u s t p w,
      Strings.Protocol.Executed ed (StringCallback.ops fn b.callback)
        (Invocation.request ⟨v,q,.closure fn b⟩).input h (.normal none,u) ∧
      Strings.Coerced (StringCallback.ops fn b.callback).strings u v .string
        StringScripts.codec.asText (.normal s,t) ∧
      Strings.Coerced (StringCallback.ops fn b.callback).strings t q .string
        StringScripts.codec.asText (.normal p,w) ∧
      Strings.Functional.Executed (StringCallback.ops fn b.callback).strings .once
        ⟨.object fn,s,p⟩ w out := by
  obtain ⟨u,hook,coerce⟩ := ok
  cases coerce with
  | thrown | typeError => cases done
  | value a rest =>
    cases rest with
    | thrown | typeError => cases done
    | value b' sel =>
      change Strings.Replacement.Selected (StringCallback.ops fn b.callback).strings
        .once (.object fn) _ _ _ out at sel
      rw [Strings.Replacement.Selected,StringCallback.callable,ite_eq_left rfl] at sel
      exact ⟨_,_,_,_,_,hook,a,b',sel⟩

theorem positions (ok : Invoked ed ⟨v,q,.closure fn b⟩ h out)
    (done : out.result = .normal result) :
    ∃ s p w, Strings.Replacement.Matches s p .once 0 out.attempted ∧
      Strings.Functional.Prior (StringCallback.ops fn b.callback).strings
        ⟨.object fn,s,p⟩ w out.attempted out.heap ∧ Text.Representable result := by
  obtain ⟨_,s,_,p,w,_,_,_,ran⟩ := called ok done
  exact ⟨s,p,w,ran.complete done⟩

theorem at_position {b : Body}
    (ok : Strings.Functional.Applied (StringCallback.ops fn b.callback).strings
      ⟨.object fn,s,m⟩ h i (.normal v,u)) :
    ∃ t a, Evaluated h m (.ofNat i) s b a t ∧
      Strings.Coerced (StringCallback.ops fn b.callback).strings t (text a)
        .string StringScripts.codec.asText (.normal v,u) := by
  obtain ⟨x,t,call,cast⟩ := Strings.Functional.normal ok
  obtain ⟨_,_,_,_,_,args,run,done⟩ := entered b fn h _ call
  rw [parameters] at args
  cases args
  cases done
  exact ⟨_,_,run,cast⟩

end JsProof.Test262.StringReplacePlain

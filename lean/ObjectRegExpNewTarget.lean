import ObjectRegExpInstantiateDispatch

/-! RegExp with a distinct newTarget. Ordinary receiver slots stay
stable across the two user callbacks in this specialization. The call
to IsRegExp and the choice of pattern are made on the initial heap.
GetPrototypeFromConstructor uses newTarget. The pattern and flags
conversions receive the post-lookup, post-allocation heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReflect
open Values (Text)
open RegExpRecompile (Memory Runtime)
open RegExpInstantiate (instantiate Instantiated instantiated)
open RegExpConstructor (Ops)
variable {α S : Type}

def copy (ops : Ops S) (rt : Runtime α S) (m : Memory α S) (old : ObjectId)
    (overrideFlags : Value) (newTarget : ObjectId) : Option (RegExpRecompile.Reply α S) := do
  let (.normal (.prepare p f),t) ←
    RegExpDispatch.run ops (RegExpInstantiate.flags m) .construct m.heap old overrideFlags
    | none
  instantiate {ops with ctor := newTarget} rt {m with heap := t} p f

def Copied (ops : Ops S) (rt : Runtime α S) (m : Memory α S) (old : ObjectId)
    (overrideFlags : Value) (newTarget : ObjectId) (out : RegExpRecompile.Reply α S) :=
  ∃ p f t, RegExpDispatch.Ran ops (RegExpInstantiate.flags m) .construct m.heap old overrideFlags
      (.normal (.prepare p f),t) ∧
    Instantiated {ops with ctor := newTarget} rt {m with heap := t} p f out

theorem copied (ok : copy ops rt m old overrideFlags newTarget = some out) :
    Copied ops rt m old overrideFlags newTarget out := by
  obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next => exact ⟨_,_,_,RegExpDispatch.run_iff.mp hit,instantiated rest⟩
  next => cases rest

theorem ordered {ops : Ops S} {rt : Runtime α S} {m : Memory α S}
    (ok : Copied ops rt m old overrideFlags newTarget out) :
    ∃ p f t base u i h s v flags w,
      RegExpDispatch.Ran ops (RegExpInstantiate.flags m) .construct m.heap old overrideFlags
        (.normal (.prepare p f),t) ∧
      Get ops.getter t newTarget RegExpConstructor.protoKey (.object newTarget) ops.fuel
        (.normal (.object base),u) ∧
      u.allocate (RegExpConstructor.raw base) = (i,h) ∧ u.node i = none ∧ m.slots i = none ∧
      RegExpConstructor.Converted ops h p (.normal s,v) ∧
      RegExpConstructor.Converted ops v f (.normal flags,w) ∧
      RegExpRecompile.Finished rt {m with heap := w} i s flags out := by
  obtain ⟨p,f,t,dispatch,built⟩ := ok
  obtain ⟨base,u,i,h,s,v,flags,w,get,allocated,fresh,empty,left,right,done⟩ := built.created
  exact ⟨p,f,t,base,u,i,h,s,v,flags,w,dispatch,get,allocated,fresh,empty,left,right,done⟩

end JsProof.Objects.RegExpReflect

import Test262ProxyKeyOrder

/-! Preserve the *partial* property descriptor supplied to a Proxy's
defineProperty callback. The callback stores the fresh argument in a
separate object before passing the same object to Reflect.defineProperty. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IntegrityPatch
open Objects
open Objects.Properties (Fields Field)
open IntegrityHandler (root target proxy trap handler)

abbrev World := Heap Unit
def saved := 5
def getter := 6
def setter := 7
def inert : Calls Unit := fun _ _ _ h => (.typeError,h)

def reflection : Reflection.Ops Unit where
  conversion := ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩
  toPrimitive := 1
  render := DescriptorScripts.primitiveText
  attributes := ⟨inert,fun _ f => f == getter || f == setter⟩
  dispatch := Reflection.ordinary root inert

def material (d : Fields) := Reflection.Trap.descriptor root d

def save (h : World) (k : Key) (id : ObjectId) : Option World := do
  let (.normal true,u) ← Objects.set inert h saved k (.object id) (.object saved) 2 | none
  return u

def args (k : Key) (id : ObjectId) := [Reflection.Trap.keyValue k, Objects.Value.object id]

def callback (h : World) (k : Key) (d : Fields) : Option (Outcome Unit Bool) := do
  let (id,u) := h.allocate (material d)
  let t ← save u k id
  let (.normal (.primitive (.flag ok)),final) ← Reflection.run reflection t .define
      (.object target) (args k id) | none
  return (.normal ok,final)

def define (h : World) (fn receiver arg : ObjectId) (k : Key) (d : Fields) :
    Outcome Unit Bool :=
  if IntegrityHandler.receives fn receiver arg then
    (callback h k d).getD (.typeError,h)
  else (.typeError,h)

def hooks : Integrity.Proxy.Hooks Unit where
  base := IntegrityHandler.base
  define := define
  prevent h _ _ _ := (.typeError,h)
  extensible h _ _ _ := (.typeError,h)

def ops := Integrity.Proxy.ops hooks

def Forwarded (h final : World) (k : Key) (d : Fields) (ok : Bool) :=
  ∃ id u t, Reflection.Trap.arguments root target h (.define k d) = (.object target :: args k id,u) ∧
    h.node id = none ∧ u.node id = some (material d) ∧
    Objects.Set inert u saved k (.object id) (.object saved) 2 (.normal true,t) ∧
    Reflection.Executes reflection t .define (.object target) (args k id)
      (.normal (.primitive (.flag ok)),final)

theorem save_iff {h t : World} {k id} :
    save h k id = some t ↔ Objects.Set inert h saved k (.object id) (.object saved)
      2 (.normal true,t) := by
  constructor
  · intro ok
    obtain ⟨⟨out,u⟩,eq,ok⟩ := Assign.bind_some_iff.mp ok
    cases out with
    | normal b =>
      cases b with
      | true => cases ok; exact set_iff.mpr eq
      | false => cases ok
    | _ => cases ok
  · intro ok
    exact Assign.bind_some_iff.mpr ⟨_,set_iff.mp ok,rfl⟩

theorem called {h final : World} {k d ok}
    (done : define h trap handler target k d = (.normal ok,final)) : Forwarded h final k d ok := by
  change (callback h k d).getD (.typeError,h) = _ at done
  cases hit : callback h k d with
  | none => rw [hit] at done; cases done
  | some out =>
    rw [hit] at done
    change out = _ at done
    subst out
    obtain ⟨t,saved,called⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨out,exec,result⟩ := Assign.bind_some_iff.mp called
    split at result
    next =>
      cases result
      exact ⟨_,_,t,rfl,h.allocate_fresh (material d),h.node_allocate (material d),save_iff.mp saved,
        Reflection.run_iff.mp exec⟩
    next => cases result

end JsProof.Test262.IntegrityPatch

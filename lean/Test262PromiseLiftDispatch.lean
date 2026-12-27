import Test262PromiseLiftInvoke

/-!
catch delegates to Invoke directly. finally checks the receiver and runs SpeciesConstructor before packaging a callable argument. The two wrapper identities retain the selected constructor and handler. Restoration is restricted to the configurable intrinsic properties used by the two source clients.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift
open Objects (ObjectId)

def recover (h : Heap) (base : Target) (xs : List Val) :=
  invoke h base undef (first xs)

def closing (base : Target) (f ctor : Val) (h : Heap) :=
  let t := if callable f then {h with extra := {h.extra with captures := some (ctor,f)}} else h
  let (a,b) := arguments f
  invoke t base a b

def cleanup (h : Heap) (base : Target) (xs : List Val) : Option End :=
  if isObject base.value then
    resume (species h base.location base.value) (closing base (first xs))
  else some (.typeError,h)

def callGetter (h : Heap) (v : Val) : Option End := do
  let p ← h.node native
  let some (.accessor (some fn) ..) := p.own speciesKey | none
  return calls fn v [] h

-- Promise.then.call(...) is intentionally distinct from a call on the
-- prototype. The missing static property faults before call is obtained.
def absent (h : Heap) : Option End := do
  let (.normal (.primitive .undef),t) ← read h native thenKey (.object native) | none
  return (.typeError,t)

def Trial.raw (p : Trial) (h : Heap) : Option End :=
  match p.method with
  | .recover => recover h p.base p.args
  | .cleanup => cleanup h p.base p.args
  | .chain => perform p.base (first p.args) (second p.args) h
  | .absentStatic => absent h
  | .speciesGetter => callGetter h p.base.value

def restore (h : Heap) (id : ObjectId) (key : Objects.Key) (d : Objects.Descriptor) : Option Heap := do
  let o ← h.node id
  let old ← o.own key
  guard old.configurable
  return log (h.setNode id (o.put key d)) (.restore id key)

def Trial.finish (p : Trial) (h : Heap) : Option Heap :=
  if p.ctor == .replace then restore h native speciesKey speciesDesc
  else if p.base == .proxy then restore h proto thenKey (methodDesc builtin)
  else some h

def Trial.run (p : Trial) : Option End := do
  let (answer,t) ← p.raw p.initial
  return (answer,← p.finish t)

theorem cleanup_primitive (base : Target) (h : Heap) (args : List Val)
    (no : isObject base.value = false) :
    cleanup h base args = some (.typeError,h) := by
  rw [cleanup,no]
  rfl

theorem cleanup_abrupt (base : Target) (h t : Heap) (args : List Val) (e : Val)
    (object : isObject base.value = true)
    (fault : species h base.location base.value = some (.throwValue e,t)) :
    cleanup h base args = some (.throwValue e,t) := by
  rw [cleanup,object,fault]
  rfl

theorem cleanup_wrapped (base : Target) (h k : Heap) (f ctor : Val) (more : List Val)
    (object : isObject base.value = true)
    (selected : species h base.location base.value = some (.normal ctor,k))
    (fn : callable f = true) :
    cleanup h base (f :: more) =
      invoke {k with extra := {k.extra with captures := some (ctor,f)}} base
        (wrapper false) (wrapper true) := by
  rw [cleanup,object,selected]
  change closing base f ctor k = _
  unfold closing
  rw [fn,(routed f fn).1]
  rfl

theorem cleanup_forward (base : Target) (h k : Heap) (f ctor : Val) (more : List Val)
    (object : isObject base.value = true)
    (selected : species h base.location base.value = some (.normal ctor,k))
    (fn : callable f = false) :
    cleanup h base (f :: more) = invoke k base f f := by
  rw [cleanup,object,selected]
  change closing base f ctor k = _
  unfold closing
  rw [fn,noncallable f fn]
  rfl

theorem catch_forward (h : Heap) (base : Target) (v : Val) (more : List Val) :
    recover h base (v :: more) = invoke h base undef v := rfl

end JsProof.Test262.PromiseLift

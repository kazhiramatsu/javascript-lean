import Test262ErrorIdentityCreate

/-!
In the ordinary ECMA graph the stack read is absent. Even if an engine provides any value on a successful stack read, copying it, the prototype and constructor and adding an Error Symbol.toStringTag cannot supply the ErrorData slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorIdentity
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (tags text ownsData)
open ErrorFamily (Family)

open ErrorText (messageKey)

def partialObject : Object :=
  { prototype := some (Target.here.proto (.basic .error))
    properties := [(constructorKey,.fresh (.object (Target.here.ctor (.basic .error)))),
      (messageKey,.fresh (text []))] }

def unfinished := (place seed false partialObject).2
def fakeId := seed.nodes.length
def sample := create unfinished .here (.basic .error)
def stackKey := varKey "stack"

theorem absent_read (call : Calls (List ObjectId)) :
    Get call sample.2 unfinished.nodes.length stackKey (.object unfinished.nodes.length) 3
      (.normal .undef,sample.2) :=
  get_iff.mpr rfl

def imitation (stack : V) := partialObject.put stackKey (.fresh stack)
def staged (stack : V) := sample.2.setNode fakeId (imitation stack)
def asError := text (ascii "Error")
def labelled (stack : V) := (imitation stack).put Tagging.tagKey (.fresh asError)
def disguised (stack : V) := (staged stack).setNode fakeId (labelled stack)

theorem copy_fails (stack : V) (call : Calls (List ObjectId)) :
    let t := staged stack
    let u := disguised stack
    let p := Target.here.proto (.basic .error)
    isError sample.2 sample.1 = true ∧
    Lineage.isPrototypeOf (tags call).realm t (.object p) (.object fakeId) = some (.normal true,t) ∧
    Get call t fakeId constructorKey (.object fakeId) 1 (.normal (.object (Target.here.ctor (.basic .error))),t) ∧
    Get call t fakeId stackKey (.object fakeId) 1 (.normal stack,t) ∧
    Set call t fakeId Tagging.tagKey asError (.object fakeId) 3 (.normal true,u) ∧
    Get call u fakeId Tagging.tagKey (.object fakeId) 1 (.normal asError,u) ∧
    Tagging.Describes (tags call) u (.object fakeId)
      (.normal (text (ascii "[object Error]")),u) ∧
    isError u (.object fakeId) = false := by
  have real := (ready.placed false partialObject).create .here (.basic .error)
  have fake : isError (staged stack) (.object fakeId) = false := by
    have keep : isError sample.2 (.object fakeId) = false :=
      (old_brand unfinished true (error (Target.here.proto (.basic .error)))
        (i:=fakeId) (by decide)).trans (ready.live.fresh false partialObject)
    exact (ignores_properties sample.2 (.object fakeId) fakeId (imitation stack)).trans keep
  exact ⟨real.2,rfl,get_iff.mpr rfl,get_iff.mpr rfl,set_iff.mpr rfl,get_iff.mpr rfl,
    Tagging.sound rfl,(ignores_properties (staged stack) (.object fakeId) fakeId (labelled stack)).trans fake⟩

theorem not_constructor (h : Store) (r : Target) (k : Kind) (ok : Ready h) :
    isError h (.object (r.ctor k)) = false ∧ isError h (.object (r.proto k)) = false :=
  ⟨ok.absent _ (linked r k).2.2.1,ok.absent _ (linked r k).2.2.2⟩

end JsProof.Test262.ErrorIdentity

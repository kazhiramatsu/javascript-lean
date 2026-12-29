import Test262GeneratorAwaitGlobal

/-!
An async declaration calls a nested synchronous function. The
generator variant immediately requests its first step. Synchronous
side effects finish before the async call returns its settled promise.
The capability is fresh and there are no subscribers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorAwait
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (fn generatorBase functionProto link prototypeObject)
open LiteralMethod (initial read save record globalId)

def pending : World :=
  {declared with extra := {declared.extra with promises := declared.extra.promises.alloc}}

def body (strict : Bool) (v : V) (h : World) :=
  set strict "await" v (record h .body)

def returned (star strict : Bool) (v : V) :=
  GeneratorEnter.run star (body strict v) pending

def fulfill (t : World) : Option World := do
  let s ← t.extra.promises.settle declared.extra.promises.fresh (.fulfilled (.scalar .undef))
  return {t with extra := {t.extra with promises := s}}

def nested (star strict : Bool) (v : V) : Option World := do
  fulfill (← returned star strict v)

def observation (star strict : Bool) (v : V) : Option V := do
  let h ← nested star strict v
  let .settled (.fulfilled (.scalar .undef)) ←
    h.extra.promises.lookup declared.extra.promises.fresh | none
  let [] := h.extra.promises.queue | none
  let [] := h.extra.promises.unhandled | none
  let [.body] := h.extra.events | none
  readGlobal h

theorem prior (star : Bool) :
    readGlobal (if star then (GeneratorEnter.stage pending).h else pending) = some .undef ∧
    pending.extra.promises.lookup declared.extra.promises.fresh = some (.pending []) := by
  refine ⟨?_,Async.State.allocated _⟩
  cases star <;> rfl

theorem resume {star strict : Bool} {v t} (ok : nested star strict v = some t) :
    ∃ u, GeneratorEnter.Ran (body strict v) pending star u ∧ fulfill u = some t := by
  obtain ⟨_,ok,done⟩ := unpack ok
  exact ⟨_,GeneratorEnter.ran ok,done⟩

theorem synchronous (star strict : Bool) (v : V) :
    observation star strict v = some v := by
  cases star <;> cases strict <;> rfl

end JsProof.Test262.GeneratorAwait

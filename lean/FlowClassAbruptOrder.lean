import FlowClassAbruptAssert
import Test262ComputedAbruptFacts

/-! Rule-level consequences for missing, uncallable, object-returning
    and throwing conversion hooks. All retain the exact event sequence. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.KeyAbruptFlow
open Values Objects KeyAbrupt
open Flow (Runs)
open Flow.Effect (Implements)

variable {s : Scope} {h t : Store} {id fid : ObjectId}
  {events : List Event} {status : Except Fault JSVal}

theorem unbound {term : Term}
    (fresh : lowerName term.name = true)
    (absent : lookup term.name s.global.toList = none) :
    Runs machine (computed s term) h ⟨.error (.unbound term.name),[.resolve term.name]⟩ h :=
  (computed_iff _ _).mpr (KeyAbrupt.unbound _ fresh absent)

theorem fallback (missing : getMethodValue h id .exotic = some .undef)
    (converted : Runs machine (ordinary s id [.toString,.valueOf]) h ⟨status,events⟩ t) :
    Runs machine (convertObject s id) h ⟨status,.read id .exotic::events⟩ t :=
  (convertObject_iff _ _).mpr (KeyAbrupt.fallback missing ((ordinary_iff _ _ _).mp converted))

theorem skip {key : Method} {keys : List Method} {fn : JSVal}
    (found : getMethodValue h id key = some fn)
    (missing : s.callable fn = none)
    (remaining : Runs machine (ordinary s id keys) h ⟨status,events⟩ t) :
    Runs machine (ordinary s id (key::keys)) h ⟨status,.read id key::events⟩ t :=
  (ordinary_iff _ _ _).mpr (skip_noncallable found missing ((ordinary_iff _ _ _).mp remaining))

theorem uncallable (found : getMethodValue h id .exotic = some (.object fid))
    (missing : s.callable (.object fid) = none) :
    Runs machine (convertObject s id) h ⟨.error .typeError,[.read id .exotic]⟩ h :=
  (convertObject_iff _ _).mpr (no_exotic_fallback found missing)

theorem invalid_result {returned : ObjectId}
    (found : getMethodValue h id .exotic = some (.object fid))
    (applied : Runs machine (call s (.object fid) (.object id) [stringHint]) h
      ⟨.ok (.object returned),events⟩ t) :
    Runs machine (convertObject s id) h ⟨.error .typeError,.read id .exotic::events⟩ t :=
  (convertObject_iff _ _).mpr (exotic_object_invalid found ((call_iff _ _ _ _).mp applied))

theorem throws {fn : JSVal} (raises : s.callable fn = some (.closure .raising))
    (h : Store) (receiver : JSVal) (args : List JSVal) :
    ∃ ready : Store, ∃ id proto after, Runs machine (call s fn receiver args) h
      ⟨.error (.thrown (.object id)),[.invoke fn receiver args]⟩ after ∧
      ready.node id = none ∧ after.node id = some (errorInstance proto []) ∧
      after.extra.cell = h.extra.cell ∧ ∀ a, findSlot after a = findSlot h a := by
  obtain ⟨ready,id,proto,after,called,pure⟩ := call_throws raises h receiver args
  exact ⟨ready,id,proto,after,(call_iff _ _ _ _).mpr called,pure⟩

end JsProof.Test262.Classes.KeyAbruptFlow

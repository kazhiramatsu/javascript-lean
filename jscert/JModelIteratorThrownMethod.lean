import JModelIteratorThrownHeritage
import JModelIteratorObservedHelper

/-!
Quantification over all callback tables suffices to force a data descriptor. Specialize to a table that always throws, then transport the actual method identity to every read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorThrown
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist)
open IteratorTrace (Memory Cell root Response)
open GeneratorMeta (V key guarded)
open IteratorClosure (closedKey on userReturn)
open IteratorInnerThrow (Layout Site hooks context helper)
open Keyed.Constructor (nextKey doneKey valueKey)
variable {i j c fn : ObjectId} {h u t z : Memory}
  {p : IteratorInnerThrow.Program} {l : Layout} {fixed : Bool}
  {v : V} {field : IteratorClosure.Field} {call : Calls Cell} {flag : Bool}
open IteratorClassFields (Plain static_iff)
open IteratorObserved (peek peek_iff)
open IteratorAdapters (prototype prototype_iff install install_iff)
open FromClient (derive derived)
open IteratorInnerThrow (Inner)

theorem data_method :
    Ends (peek i nextKey (.object fn)) h () h ↔
      ∀ op : Calls Cell, Get op h i nextKey (.object i) h.nodes.length (.normal (.object fn),h) := by
  rw [peek_iff,and_iff_left rfl]
  refine ⟨fun hit => IteratorPlan.static_get hit,?_⟩
  intro all
  let bad : Calls Cell := fun _ _ _ st => (.typeError,st)
  have plain : Plain bad := by
    intro _ _ _ _ eq
    cases eq
  exact (static_iff (call := bad) @plain (by intro eq; cases eq)).mpr (IteratorApply.read_iff.mpr (all bad))

def InnerClass (h : Memory) (c fn : ObjectId) (z : Memory) :=
  ∃ t i obj id, Ends derive h c t ∧ Ends (prototype c) t i t ∧
    t.node i = some obj ∧ Ends (install i obj false) t id z ∧
    Ends (peek i nextKey (.object fn)) z () z

theorem inner_iff : InnerClass h c fn z ↔ Inner h c fn z := by
  constructor
  · rintro ⟨t,i,obj,id,made,read,found,added,seen⟩
    exact ⟨t,i,obj,derived.mp made,prototype_iff.mp read,found,congrArg Prod.fst
      (install_iff.mp added),data_method.mp seen⟩
  · rintro ⟨t,i,obj,made,read,found,rfl,seen⟩
    exact ⟨t,i,obj,_,derived.mpr made,prototype_iff.mpr read,found,
      install_iff.mpr rfl,data_method.mpr seen⟩

theorem inner_checked :
    InnerClass h c fn z ↔ IteratorInnerThrow.innerClass h = some (c,fn,z) := by
  refine ⟨?_,fun hit => inner_iff.mpr (IteratorInnerThrow.inner_declared hit)⟩
  rintro ⟨t,i,obj,id,made,read,found,added,seen⟩
  rw [IteratorInnerThrow.innerClass,IteratorShape.derived_iff.mpr (derived.mp made)]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [prototype_iff.mp read]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [found]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [install_iff.mp added]
  dsimp only
  rw [(peek_iff.mp seen).1]
  rfl

end JsProof.JSCert.Registered.IteratorThrown

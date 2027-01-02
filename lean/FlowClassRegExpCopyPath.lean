import FlowClassRegExpBrand

/-! Record the inherited @@match descriptor independently of fresh
    receiver identities. A constructor allocated on this path reads
    the intrinsic, without invoking a getter selected by spare slots. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCopy.CopyFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Values (Text)
open RegExpModifier (Source Entered ctorName entered createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff scopeAfter reconstruct)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpContext (Literal)
open RegExpContext.ContextFlow (Plan heapCell)
open StringScripts (World State matchKey)
open StringScripts.StringFlow (Code OutcomeCode V)
open StringFlags (Realm Scope original)

open StringFlags (prototype matcher)
open SpeciesConstructor (ctorKey)

def Native (h : World) :=
  ∃ o, h.node prototype = some o ∧ o.own matchKey = some (.data (.object matcher) true false true)

def Constructor (h : World) :=
  ∃ o, h.node prototype = some o ∧ o.own ctorKey =
    some (.data (.object StringMatchIterator.ctor) true false true)

theorem initial_native : Native RegExpModifier.initial.heap := ⟨_,rfl,rfl⟩

theorem identity_native (f : RegExpUndefined.Form) : Native (RegExpUndefined.initial f).heap := by
  cases f <;> exact ⟨_,rfl,rfl⟩

theorem identity_ctor (f : RegExpUndefined.Form) : Constructor (RegExpUndefined.initial f).heap := by
  cases f <;> exact ⟨_,rfl,rfl⟩

theorem Native.next {r s p i u} (known : Native r.heap) (entry : Entered r s p i u) :
    Native u.heap := by
  obtain ⟨o,node,found⟩ := known
  exact ⟨o,entry.frame _ _ node,found⟩

theorem Native.read {r s p i u} (known : Native r.heap) (entry : Entered r s p i u) :
    native u.heap i = true := by
  obtain ⟨o,node,found⟩ := known.next entry
  refine decide_eq_true ?_
  rw [search,entry.receiver]
  change search _ prototype matchKey 2 = _
  rw [search,node]
  dsimp only
  rw [found]
  rfl

theorem Constructor.reuse {r s p i u} (known : Native r.heap)
    (ctor : Constructor r.heap) (entry : Entered r s p i u) : RegExpIdentity.Identity s u i := by
  apply RegExpIdentity.identity
  obtain ⟨o,node,found⟩ := ctor
  have mark := known.read entry
  rw [RegExpIdentity.same,mark,Bool.true_and]
  refine decide_eq_true ?_
  rw [search,entry.receiver]
  change search _ prototype ctorKey 2 = _
  rw [search,entry.frame _ _ node]
  dsimp only
  rw [found]
  rfl

end JsProof.Test262.RegExpCopy.CopyFlow

import FlowClassRegExpAlias
import FlowClassRegExpDisplay

/-! Both regular expressions have their own initialized lastIndex
    and share the flag and source accessors. The prototype frame
    survives both allocations and does not depend on spare slots. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpIdentity.IdentityFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open RegExpModifier (Source ctorName entered createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff scopeAfter reconstruct)
open RegExpMatch.AccessFlow (check_effect checked assign assign_effect assigned)
open RegExpContext.ContextFlow (Plan heapCell)
open StringFlags (Realm Scope)
open RegExpCopy (Pair Cloned cloned)
open RegExpCopy.CopyFlow (Represents choose choose_iff identity_native identity_ctor clone clone_iff)
open RegExpCoercion.CoerceFlow (undefinedPlan undefined_iff)
open RegExpUndefined (Form initial)
open PrimitiveHome (key)

open RegExpObservation (Field EqualAll inspect equal)
open StringFlags (prototype reading)

structure Accessors (h : World) : Prop where
  stable : ∃ o, h.node prototype = some o ∧
    o.own RegExpConstructor.sourceKey = some (RegExpDisplay.descriptor RegExpSource.fn) ∧
    ∀ f : RegExpFlags.Flag, o.own f.key = some (.accessor (some (reading f)) none false true)

theorem accessors (f) : Accessors (initial f).heap := by
  cases f <;> exact ⟨_,rfl,rfl,fun g => by cases g <;> rfl⟩

theorem Accessors.after {r s p i u} (ok : Accessors r.heap)
    (entry : RegExpModifier.Entered r s p i u) : Accessors u.heap := by
  obtain ⟨o,node,props⟩ := ok.stable
  exact ⟨_,entry.frame _ _ node,props⟩

theorem inspect_all {r : Realm} {i s} (ok : Accessors r.heap)
    (node : r.heap.node i = some StringFlags.literal)
    (flags : StringFlags.original r.scope i = some s.x.code) (field : Field) :
    inspect r i (original s) field = true := by
  obtain ⟨o,parent,src,prop⟩ := ok.stable
  cases field with
  | source =>
    refine decide_eq_true ?_
    rw [search,node]
    change search _ prototype RegExpConstructor.sourceKey 2 = _
    rw [search,parent]
    dsimp only
    rw [src]
  | index =>
    refine decide_eq_true ?_
    rw [search,node]
    rfl
  | flag f =>
    refine decide_eq_true ⟨flags,?_⟩
    rw [search,node]
    have absent : StringFlags.literal.own f.key = none := by cases f <;> rfl
    dsimp only
    rw [absent]
    change search _ prototype f.key 2 = _
    rw [search,parent]
    dsimp only
    rw [prop]
    rfl

theorem all_read {s f a} (proof : Cloned (initial f) ⟨s,none⟩ a) (fields : List Field) :
    EqualAll a.final a.i a.j (original s) fields := by
  have same := ((accessors f).after proof.source).after proof.target
  have second := RegExpCopy.code proof.target
  change StringFlags.original a.final.scope a.j = some s.x.code at second
  apply RegExpObservation.compared
  induction fields with
  | nil => rfl
  | cons field fields ih =>
    rw [List.all_cons,equal,inspect_all same proof.earlier proof.originalFlags,
      inspect_all (s := s) same proof.target.receiver second,ih]
    rfl

end JsProof.Test262.RegExpIdentity.IdentityFlow

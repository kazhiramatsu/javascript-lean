import Test262RegExpFlagViews

/-! Computed read of one individual property. The prototype receives
undefined. An actual RegExp reads its own original flag list through
the inherited getter. An inherited accessor alone cannot confer a brand. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpFlagEntries
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpFlags (Flag)
open RegExpInventory (Target extract Extracted extracted)
open StringFlags (prototype reading)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpIterator (globalId functionPrototype callId)
open PrimitiveHome (key)
open RegExpFlagViews (create Created created initial native argument Arg build proxyName callVia
  typeError fresh)
open RegExpModifier (Source)

def resolvedFlag (r : StringFlags.Realm) (i : ObjectId) (f : Flag) :=
  decide (search r.heap i f.key 3 =
    some (some ⟨prototype,.accessor (some (reading f)) none false true⟩))

theorem observed (ok : resolvedFlag r i f = true) :
    Get (StringFlags.getter r.scope) r.heap i f.key (.object i) 3
      (RegExpFlags.has prototype (StringFlags.original r.scope) f (.object i),r.heap) := by
  refine ⟨_, search_iff.mpr (of_decide_eq_true ok),?_⟩
  apply read_iff.mpr
  change StringFlags.getter r.scope (reading f) (.object i) [] r.heap = _
  rw [StringFlags.getter,StringFlags.found]

def before (fs : List Flag) :=
  resolve initial.heap [RegExpModifier.ctorName,RegExpModifier.proto] &&
    fs.all (resolvedFlag initial prototype)

def Before (fs : List Flag) :=
  Resolved initial.heap [RegExpModifier.ctorName,RegExpModifier.proto] ∧
    ∀ f ∈ fs, Get (StringFlags.getter initial.scope) initial.heap prototype f.key
      (.object prototype) 3 (.normal .undef,initial.heap)

theorem prototype_read (ok : before fs = true) : Before fs := by
  obtain ⟨path,all⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨resolved path,?_⟩
  clear path ok
  induction fs with
  | nil => intro f mem;cases mem
  | cons f fs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp all
    intro k mem
    cases mem with
    | head =>
      have hit := observed a
      rw [RegExpFlags.has_prototype (show StringFlags.original initial.scope prototype = none from rfl)] at hit
      exact hit
    | tail _ m => exact ih b k m

def verify (r : StringFlags.Realm) (i : ObjectId) (codes : Text) : List Flag → List Bool → Bool
  | [],[] => true
  | f :: fs,b :: bs => resolvedFlag r i f && decide (codes.contains f.unit = b) && verify r i codes fs bs
  | _,_ => false

inductive Fields (r : StringFlags.Realm) (i : ObjectId) (codes : Text) :
    List Flag → List Bool → Prop
  | done : Fields r i codes [] []
  | next : Get (StringFlags.getter r.scope) r.heap i f.key (.object i) 3
      (.normal (.primitive (.flag b)),r.heap) →
      codes.contains f.unit = b → Fields r i codes fs bs →
      Fields r i codes (f :: fs) (b :: bs)

theorem fields (brand : StringFlags.original r.scope i = some codes)
    (ok : verify r i codes fs bs = true) : Fields r i codes fs bs := by
  induction fs generalizing bs with
  | nil => cases bs with | nil => exact .done | cons => cases ok
  | cons f fs ih =>
    cases bs with
    | nil => cases ok
    | cons b bs =>
      obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp a
      have hit := observed d
      have eq := of_decide_eq_true e
      rw [RegExpFlags.has_slot brand,eq] at hit
      exact .next hit eq (ih c)

end JsProof.Test262.RegExpFlagEntries

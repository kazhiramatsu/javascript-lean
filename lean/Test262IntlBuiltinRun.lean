import Test262IntlBuiltinData

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.IntlBuiltin
open Objects
open GeneratorMeta (V key ascii flag str)
open TemporalBuiltin (Parents Target Live)
open Constructors (Binds)

theorem callable (s : Site) : s.target.callable = true := by cases s <;> rfl

theorem functionTag (s : Site) : s.target.display = str "[object Function]" := by
  cases s <;> rfl

def Local (strict : Bool) (i : ObjectId) : Form → Prop
  | .localName x => TemporalBuiltin.Bound strict x i
  | _ => True

def Prototype (h : Heap S) (calls : IntrinsicType.Callability) (i : ObjectId) : Site → Prop
  | .member _ => TemporalBuiltin.Last h calls i (.own false)
  | .constructor _ => ∃ j, IntrinsicOwn.Reads h i (key "prototype") (.object j) ∧ calls j = false

structure Observed (strict : Bool) (p : Program) {S : Type} (h : Heap S)
    (calls : IntrinsicType.Callability) (ids : Parents) (root i : ObjectId) : Prop where
  resolved : TemporalBuiltin.Resolved strict h root i p.site.target
  binding : Local strict i p.form
  typeOf : IntrinsicType.typeOf calls (.object i) = str "function"
  display : ∀ realm call, Tagging.run (TemporalBuiltin.operations realm call calls)
    h (.object i) = some (.normal (str "[object Function]"),h)
  extensible : IntrinsicIntegrity.API.extensible.exec Integrity.ordinary h (.object i) =
    some (.normal (flag true),h)
  parent : ∀ realm, Lineage.objectGet realm h (.object i) =
    some (.normal (.object ids.function),h)
  prototype : Prototype h calls i p.site

theorem prototype {S : Type} {h : Heap S} {calls ids root i} {s : Site}
    (live : Live h calls ids root i s.target) : Prototype h calls i s := by
  cases s with
  | member => exact TemporalBuiltin.last (q := .own false) live rfl
  | constructor =>
    obtain ⟨_,node,_,_,_,j,_,hit,_,nc⟩ := live.subject
    exact ⟨j,IntrinsicOwn.reads node hit,nc⟩

theorem observed {S : Type} {h : Heap S} {calls ids root i} {p : Program} (strict : Bool)
    (live : Live h calls ids root i p.site.target) : Observed strict p h calls ids root i := by
  obtain ⟨o,node,ext,parent,_⟩ := live.subject
  refine ⟨TemporalBuiltin.resolved strict live.paths,?_,?_,?_,
    IntrinsicIntegrity.Open.executed ⟨o,node,ext⟩ .extensible,?_,prototype live⟩
  · cases p.form with
    | localName x => exact TemporalBuiltin.bound strict x i
    | _ => trivial
  · rw [IntrinsicType.typeOf,live.callable,callable]; rfl
  · intro realm call
    rw [TemporalBuiltin.display_run live,functionTag]
  · intro realm
    rw [Lineage.object_agrees]
    rw [callable] at parent
    exact Lineage.direct_iff.mpr ⟨o,node,by rw [parent]; rfl⟩

structure Verified (strict helper : Bool) (p : Program) : Prop where
  harness : p.site.helper = helper
  listed : p.site.Listed
  form : p.form.suited p.site = true
  allRealms : ∀ (S : Type) (h : Heap S) calls ids root i,
    Live h calls ids root i p.site.target → Observed strict p h calls ids root i
  realized : ∃ h : Heap Unit, ∃ calls ids root i,
    Live h calls ids root i p.site.target ∧ Observed strict p h calls ids root i

theorem verified {helper p} (ok : check helper p = true) (strict : Bool) :
    Verified strict helper p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  have witness := TemporalBuiltin.Example.live p.site.target
  exact ⟨ok.1.1,listed ok.1.2,ok.2,fun _ _ _ _ _ _ live => observed strict live,
    ⟨_,_,_,_,_,witness,observed strict witness⟩⟩

end JsProof.Test262.IntlBuiltin

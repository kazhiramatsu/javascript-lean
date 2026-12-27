import Test262ClassOverrideRealm

/-!
A class definition installs an own descriptor without invoking the
inherited accessor. On the same pre-heap, assignment would invoke that
setter and propagate its fresh Test262Error.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassOverride
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)

def poison (message : Text) : Objects.Calls State := fun _ _ _ h =>
  let error : Object := {prototype := some (SuperErrors.testCtor + 1), properties :=
    [(key "message",.fresh (.primitive (.text message)))]}
  let (id,t) := h.allocate error
  (.throwValue (.object id),t)

def WouldThrow (s : Site) (target : Target) (msg : Text) :=
  ∃ err t, poison msg s.base.setter (.object (target.owner s.cls)) [.object s.fn] s.heap =
      (.throwValue err,t) ∧
    Objects.Set (poison msg) s.heap (target.owner s.cls) (key target.name) (.object s.fn)
      (.object (target.owner s.cls)) s.heap.nodes.length (.throwValue err,t)

theorem counterfactual {s : Site} {target : Target} (hit : Inherited target s)
    (accessor : target ≠ .valueOf) (msg : Text) : WouldThrow s target msg := by
  unfold Inherited Site.prior at hit
  cases target with
  | valueOf => exact False.elim (accessor rfl)
  | constructor | method | staticMethod =>
    unfold Target.inherited at hit
    exact ⟨.object s.heap.nodes.length,_,rfl,ClassDefinition.inherited_setter hit rfl⟩

def Site.install (target : Target) (s : Site) :=
  ClassBuild.define s.heap (target.owner s.cls) (key target.name) (method s.fn)

def Installed (s : Site) (target : Target) (h : World) :=
  Defined s.heap (target.owner s.cls) (key target.name) (method s.fn) h

theorem install_iff {s : Site} {target : Target} {h : World} :
    s.install target = some h ↔ Installed s target h := ClassBuild.define_iff

theorem Installed.own {s : Site} {target : Target} {h : World} (ok : Installed s target h) :
    (∃ o, h.node (target.owner s.cls) = some o ∧ o.own (key target.name) = some (method s.fn)) ∧
      h.extra = s.heap.extra ∧ ∀ j, j ≠ target.owner s.cls → h.node j = s.heap.node j :=
  ClassDefinition.Defined.effect ok

def Named (s : Site) (target : Target) (h : World) (msg : Text) :=
  target.setup = some s ∧ Inherited target s ∧ Installed s target h ∧
    (target ≠ .valueOf → WouldThrow s target msg)

def setup (target : Target) : Option (Site × World) := do
  let s ← target.setup
  guard (s.overrides target)
  return (s,← s.install target)

theorem setup_iff {s : Site} {target : Target} {h : World} {msg : Text} :
    setup target = some (s,h) ↔ Named s target h msg := by
  constructor
  · intro ok
    obtain ⟨_,chosen,ok⟩ := unpack ok
    obtain ⟨_,check,ok⟩ := unpack ok
    obtain ⟨_,created,done⟩ := unpack ok
    cases done
    have hit := overrides_iff.mp (guarded check)
    exact ⟨chosen,hit,install_iff.mp created,fun no => counterfactual hit no msg⟩
  · rintro ⟨chosen,hit,created,_⟩
    unfold setup
    exact repack chosen (repack (by rw [overrides_iff.mpr hit];rfl)
      (repack (install_iff.mpr created) rfl))
end JsProof.Test262.ClassOverride

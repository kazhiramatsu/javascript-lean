import Test262IntlInstanceRead

/-!
The prototype and extensibility checks share a single constructed object
and a single heap. The language option is an ordinary own property
whenever the DisplayNames construction is admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlInstance
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl (Service Request)
open IntlConstruction (initial verifyCase bound selected observed fresh constructed
  languageOptions language_read proto)

def check (s : Service) (expected : Option Service) :=
  match expected with
  | none => true
  | some e => decide (s = e)

def verify : Program → Bool
  | .constructor s => bound s (initial s) && verifyCase s .constructorParent
  | .allocated s r other => fresh s r && check s other

structure Probes (s : Service) (r : Request) (other : Option Service) : Prop where
  matchPrototype : ∀ e, other = some e → e = s
  options : r = .language → ∀ (h : Store) (call : Calls Unit),
    let p := h.allocate languageOptions
    Get call p.2 p.1 (key "type") (.object p.1) 1 (.normal (str "language"),p.2)
  sameIdentity : ∃ i t, IntlConstruction.Proper s r (initial s) i t ∧
    (∀ realm, Lineage.objectGet realm t (.object i) = some (.normal (.object proto),t)) ∧
    IntrinsicIntegrity.API.extensible.exec Integrity.ordinary t (.object i) =
      some (.normal (flag true),t)

def Passed : Program → Prop
  | .constructor s => IntlConstruction.Selected s (initial s) ∧
      IntlConstruction.Observed s .constructorParent
  | .allocated s r other => Probes s r other

theorem verified {p} (ok : verify p = true) : Passed p := by
  cases p with
  | constructor s =>
    rw [verify,Bool.and_eq_true] at ok
    exact ⟨selected ok.1,observed ok.2⟩
  | allocated s r other =>
    rw [verify,Bool.and_eq_true] at ok
    obtain ⟨i,t,made⟩ := constructed ok.1
    refine ⟨?_,fun _ => language_read,i,t,made,made.parent,made.extensible⟩
    intro e eq;subst other
    exact (show s = e from of_decide_eq_true ok.2).symm

end JsProof.Test262.IntlInstance

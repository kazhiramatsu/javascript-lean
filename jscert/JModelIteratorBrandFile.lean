import JModelIteratorBrandRequests

/-!
A derived object inherits the next function but never the private generator identity. The accepted source must have expected the resulting TypeError. A borrowed-method program reuses the same receiver binding across the entire list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorBranding
open Objects Test262
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence fetch insist emit emit_effect machine)
open IteratorObjects (Source Started Prepared)
open StringScripts (World proto getter)
open StringScripts.StringFlow (V)
open Strings.Composition (text)
open Values (Text)
open PrimitiveHome (key)
open IteratorOrigin (initial ready client owner Completed expect expect_iff)
open StringScripts.StringFlow (primitive primitive_effect allocate)
open IteratorObjects (nextKey validate)
open IteratorBrand (Request)

def derived (x : Source) (expected : Bool) (id : ObjectId) : Code World Unit :=
  (allocate (proto id)).bind fun child =>
    (expect child nextKey 3 (.object x.kind.nextId)).bind fun _ =>
      rejects x (.object child) expected

theorem derived_iff {x : Source} {expected : Bool} {u : World} (ok : Started x) :
    Ends (derived x expected x.id) x.heap () u ↔
      IteratorObjects.Inherited x x.child.1 u ∧ expected = true := by
  have made : Ends (allocate (proto x.id)) x.heap x.child.1 x.child.2 :=
    relation.mpr (Flow.Linear.runs_iff.mpr rfl)
  rw [derived,AsyncMachine.bind]
  constructor
  · rintro ⟨id,t,allocated,rest⟩
    obtain ⟨rfl,rfl⟩ := AsyncMachine.unique allocated made
    obtain ⟨_,v,read,checked⟩ := AsyncMachine.bind.mp rest
    have known := IteratorObjects.inherited ok
    have eq := (AsyncMachine.unique read (expect_iff.mpr known.lookup)).2
    obtain ⟨expected',_,same⟩ := rejects_iff.mp checked
    exact ⟨(eq.symm.trans same) ▸ known,expected'⟩
  · rintro ⟨child,rfl⟩
    have final := (Prod.mk.inj child.created).2
    subst u
    exact ⟨_,_,made,AsyncMachine.bind.mpr ⟨(),_,expect_iff.mpr child.lookup,
      rejects_iff.mpr ⟨rfl,child.failure,rfl⟩⟩⟩

theorem derived_program {x : Source} {expected : Bool} :
    Completed x (client x (derived x expected)) ↔ IteratorBrand.Verified (.derived x expected) := by
  constructor
  · rintro ⟨u,ran⟩
    obtain ⟨ok,body,_⟩ := IteratorOrigin.client_iff.mp ran
    obtain ⟨child,rfl⟩ := (derived_iff ok).mp body
    have final : x.child.2 = u.heap := (Prod.mk.inj child.created).2
    rw [← final] at child
    exact .derived ok child
  · intro ok
    cases ok with
    | derived started child =>
      exact ⟨⟨x.child.2,(ready x).scope⟩,IteratorOrigin.client_iff.mpr
        ⟨started,(derived_iff started).mpr ⟨child,rfl⟩,rfl⟩⟩

def Complete : IteratorBrand.Program → Prop
  | .derived x expected => Completed x (client x (derived x expected))
  | .borrowed x rs => Completed x (owner x (borrowed x rs))

theorem complete_iff {p : IteratorBrand.Program} : Complete p ↔ IteratorBrand.Verified p := by
  cases p with
  | derived => exact derived_program
  | borrowed => exact borrowed_program

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorBrand.Pass strict src ↔
    ∃ a b, Accepted sys w (StringRegExpScan.lexCut a b) IteratorBrand.parse strict src Complete := by
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl complete_iff.symm)

end JsProof.JSCert.Registered.IteratorBranding

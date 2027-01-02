import JModelIteratorOriginOwner
import Test262IteratorBrand

/-!
Each assignment evaluates a new primitive value. A borrowed invocation reads next and then call before checking the current receiver. Symbol allocation is reflected in the next assignment's heap.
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

open StringMethodLoan.LoanFlow (resolve resolve_iff)

def explicitCall (x : Source) (base : ObjectId) : Code World Unit :=
  (resolve ⟨nextKey,x.kind.nextId⟩ (.object base)).bind fun _ =>
    resolve ⟨key "call",x.kind.callId⟩ (.object x.kind.nextId)

theorem explicit_iff {x : Source} {h u : World} :
    Ends (explicitCall x x.kind.owner) h () u ↔ IteratorObjects.Explicit x h u := by
  rw [explicitCall,AsyncMachine.bind]
  constructor
  · rintro ⟨_,t,one,two⟩
    exact ⟨t,resolve_iff.mp (relation.mp one),resolve_iff.mp (relation.mp two)⟩
  · rintro ⟨t,one,two⟩
    exact ⟨(),t,relation.mpr (resolve_iff.mpr one),relation.mpr (resolve_iff.mpr two)⟩

def rejects (x : Source) (v : V) (expected : Bool) : Code World Unit :=
  insist expected <| insist (decide (validate x x.kind v = .typeError)) (.done ())

theorem rejects_iff {x : Source} {v : V} {expected : Bool} {h u : World} :
    Ends (rejects x v expected) h () u ↔
      expected = true ∧ validate x x.kind v = .typeError ∧ h = u := by
  rw [rejects,AsyncMachine.checked,AsyncMachine.checked,decide_eq_true_eq]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun ran => by cases relation.mp ran; rfl,fun eq => eq ▸ relation.mpr .done⟩)

def ask (x : Source) (base : ObjectId) (r : Request) : Code World Unit :=
  (primitive r.value).bind fun v =>
    (explicitCall x base).bind fun _ => rejects x v r.typeError

theorem ask_iff {x : Source} {r : Request} {h u : World} :
    Ends (ask x x.kind.owner r) h () u ↔ IteratorBrand.Asked x h r u := by
  rw [ask,AsyncMachine.bind]
  constructor
  · rintro ⟨v,t,lit,rest⟩
    rw [relation,Flow.Linear.runs_iff,primitive_effect] at lit
    obtain ⟨_,a,calls,last⟩ := AsyncMachine.bind.mp rest
    obtain ⟨want,fail,rfl⟩ := rejects_iff.mp last
    exact ⟨v,t,lit,explicit_iff.mp calls,want,fail⟩
  · rintro ⟨v,t,lit,calls,want,fail⟩
    refine ⟨v,t,?_,AsyncMachine.bind.mpr ⟨(),u,explicit_iff.mpr calls,rejects_iff.mpr ⟨want,fail,rfl⟩⟩⟩
    rw [relation,Flow.Linear.runs_iff,primitive_effect]
    exact lit

theorem receiver {x : Source} {v : V} {expected : Bool} {h u : World}
    (rejected : Ends (rejects x v expected) h () u) : v ≠ .object x.id ∧ h = u := by
  obtain ⟨_,bad,eq⟩ := rejects_iff.mp rejected
  refine ⟨fun claimed => ?_,eq⟩
  rw [IteratorObjects.valid_iff.mpr ⟨claimed,rfl⟩] at bad
  cases bad

end JsProof.JSCert.Registered.IteratorBranding

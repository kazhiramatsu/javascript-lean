import JModelIteratorBrandCalls
import FlowSeries

/-!
Borrowed calls allocate the function once. Concatenation preserves all changes to the shared world, including symbols issued in the prefix.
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

open Flow.Series (compile)

def requests (x : Source) (base : ObjectId) (rs : List Request) := compile (ask x base) rs

theorem requests_iff {x : Source} {rs : List Request} {h u : World} :
    Ends (requests x x.kind.owner rs) h () u ↔ IteratorBrand.Runs x h rs u := by
  constructor
  · induction rs generalizing h with
    | nil =>
      intro ran
      cases relation.mp ran
      exact .done
    | cons r rs ih =>
      intro ran
      obtain ⟨_,t,head,tail⟩ := AsyncMachine.bind.mp ran
      exact .cons (ask_iff.mp head) (ih tail)
  · intro all
    induction all with
    | done => exact relation.mpr .done
    | cons one _ ih => exact AsyncMachine.bind.mpr ⟨(),_,ask_iff.mpr one,ih⟩

theorem requests_append {x : Source} {base : ObjectId} {rs qs : List Request} {h u : World} :
    Ends (requests x base (rs ++ qs)) h () u ↔
      ∃ t, Ends (requests x base rs) h () t ∧ Ends (requests x base qs) t () u :=
  Flow.Series.trace_append

def borrowed (x : Source) (rs : List Request) (base : ObjectId) : Code World Unit :=
  (allocate (proto x.kind.functionPrototype)).bind fun _ => requests x base rs

theorem borrowed_iff {x : Source} {rs : List Request} {u : World} :
    Ends (borrowed x rs x.kind.owner) x.heap () u ↔
      x.heap.node (IteratorBrand.closure x).1 = none ∧
      IteratorBrand.Runs x (IteratorBrand.closure x).2 rs u := by
  have reserved : Ends (allocate (proto x.kind.functionPrototype)) x.heap (IteratorBrand.closure x).1
      (IteratorBrand.closure x).2 := relation.mpr (Flow.Linear.runs_iff.mpr rfl)
  rw [borrowed,AsyncMachine.bind]
  constructor
  · rintro ⟨i,h,made,tail⟩
    cases (AsyncMachine.unique made reserved).2
    exact ⟨x.heap.allocate_fresh _,requests_iff.mp tail⟩
  · rintro ⟨_,all⟩
    exact ⟨_,_,reserved,requests_iff.mpr all⟩

theorem borrowed_program {x : Source} {rs : List Request} :
    Completed x (owner x (borrowed x rs)) ↔ IteratorBrand.Verified (.borrowed x rs) := by
  rw [IteratorOrigin.owned_iff]
  constructor
  · rintro ⟨ok,u,hit⟩
    exact .borrowed ok (borrowed_iff.mp hit).1 (borrowed_iff.mp hit).2
  · intro ok
    cases ok with
    | borrowed started fresh all => exact ⟨started,_,borrowed_iff.mpr ⟨fresh,all⟩⟩

end JsProof.JSCert.Registered.IteratorBranding

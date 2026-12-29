import Test262TypedReverseRead

/-!
The helper is restricted to its passthrough factory. Each invocation over a
given element family threads a single shared memory through all constructors.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedReverse
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Mirror (window upper exchange)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)
open TypedSwaps (Row Cells Blank Common Complete Steps)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout bufferId targetId target secondId)
open TypedArrayBrands (Entry resolve number)
open TypedSpan (Every every)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat family)

def check : Area → Family → Body → Bool
  | .identity,_,.identity n => decide (n = 0)
  | .views,f,.views p => (f.elements true).all p.check
  | _,_,_ => false

def verify (area : Area) (p : Program) :=
  decide (p.bytes = capacity) && check area p.family p.body

inductive Ran (f : Family) : Area → Body → Prop where
  | identity : (∀ half le, ∃ t, Reused le (f.elements half) [] t ∧ Blank t) →
      Ran f .identity (.identity 0)
  | views : (∀ half le, ∃ t, Chain q le (f.elements half) [] t ∧ Valid t) →
      Ran f .views (.views q)

structure Passed (area : Area) (p : Program) : Prop where
  capacity64 : p.bytes = capacity
  order : ∀ flags : Features, flags.direct = [.passthrough]
  executed : Ran p.family area p.body

theorem verified {area : Area} {p : Program} (ok : verify area p = true) : Passed area p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨size,safe⟩ := ok
  refine ⟨size,Features.only_passthrough,?_⟩
  cases eq : p.body with
  | identity n =>
    rw [eq] at safe
    cases area with
    | views => cases safe
    | identity =>
      have zero : n = 0 := of_decide_eq_true safe
      subst n
      exact .identity fun _ _ => sequence _ _ TypedSwaps.blank
  | views q =>
    rw [eq] at safe
    cases area with
    | identity => cases safe
    | views =>
      change (p.family.elements true).all q.check = true at safe
      apply Ran.views
      intro half le
      apply coupled le TypedSwaps.blank.valid
      intro k hit
      have member := ((p.family.admitted k half).mp hit).1
      exact (checked_all _ _).mp safe k ((p.family.admitted k true).mpr ⟨member,.inl rfl⟩)

def Pass (area : Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Passed area p

theorem passBoth {area : Area} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedReverse

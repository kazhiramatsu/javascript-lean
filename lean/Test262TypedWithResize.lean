import Test262TypedWithResizeRun
import Test262TypedWithResizeRead

/-!
Source binding for direct and helper programs. Exposing the profile here
keeps the draft-only abrupt copy separate from the 2025 profiles.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedTracking (Shape Origin Transition Seen snap witness layout)
open TypedSetGate (isBig)
open TypedWith (Image Copied input)
open TypedSpan (Every every)
open TypedCallback.Read (nat increment)

variable {a : Profile} {p : Program} {e : Element} {half : Bool}

theorem covered {family : Family} (member : e ∈ kinds a family half) :
    e ∈ kinds a family true := by
  by_cases fixed : a = .extend
  · rw [kinds,ite_eq_left fixed] at member ⊢;exact member
  rw [kinds,ite_eq_right fixed] at member ⊢
  exact ((Family.admitted _ _ _).mpr ⟨((Family.admitted _ _ _).mp member).1,.inl rfl⟩)

structure Passed (a : Profile) (p : Program) : Prop where
  helpers : a ≠ .extend → ∀ flags : Features, flags.direct = [.passthrough]
  standalone : a = .extend → ∀ half, kinds a p.family half = [.int8]
  classifier : p.family = .numeric → ∀ half e, e ∈ p.family.elements half →
    (floating e = true ↔ e ∈ TypedArrayFamily.floats half)
  calls : ∃ q, Selected a p q ∧ ∀ half,
    Visits (Called a p q) (kinds a p.family half)

theorem verified (ok : verify a p = true) : Passed a p := by
  obtain ⟨q,run⟩ := selected ok
  refine ⟨fun _ => Features.only_passthrough,?_,?_,q,run,fun _ =>
    TypedArrayFamily.visits_iff.mpr fun _ mem => called run (covered mem)⟩
  · intro direct half;rw [kinds,ite_eq_left direct]
  · intro eq half e mem
    rw [eq] at mem
    exact classified mem

def Pass (a : Profile) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse a ts = some p ∧ Passed a p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse a ts = some p)
    (checked : verify a p = true) (mode : Bool) : Pass a mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedWithResize

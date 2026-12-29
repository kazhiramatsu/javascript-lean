import Test262TypedCtorSubclassBirth
import Test262TypedCtorSubclassSpread
import Test262TypedCtorSubclassRead
import Test262TypedCtorBacked

/-!
The first call reaches super with the one actual and the class as
newTarget. After it returns the lexical flag is true. The later
conversion uses InitializeTypedArrayFromTypedArray directly, so neither
throwing branch is dispatched. The two local heaps are projections of
the same live block at its recorded byte size.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorSubclass
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedCtorBacked (usable)
open TypedCtorBacked.Buffer (sourceSpecies)
open Heritage (World)

def verify (p : Program) :=
  (decide (p.before = false ∧ p.after = true ∧ p.proto = .ordinary ∧
      p.constructor = .ordinary ∧ p.bytes ≤ 1024) && usable p.bytes .uint8) &&
    (birth p.bytes).isSome

structure Origin (p : Program) : Prop where
  spread : Spread p.bytes
  newBuffer : ∃ w c g i t, Birth p.bytes w c g i t ∧
    tailCall p.before i t = (.normal (.object i),t.heap) ∧
    tailCall p.after i t = didThrow t
  counterfactual : SpeciesConstructor.Selected (sourceSpecies false)
    (TypedCtorBacked.Buffer.before false) 0 (.throwValue (.object 9),
      TypedCtorBacked.Buffer.before false)

structure Passed (p : Program) : Prop where
  source : Origin p
  size : p.bytes ≤ 1024
  chosen : p.proto = .ordinary ∧ p.constructor = .ordinary
  copied : ∀ le, TypedCtorBacked.Copy false p.bytes .uint8 .int8 le

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨both,born⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨check,admitted⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨off,on,proto,ctor,limit⟩ := of_decide_eq_true check
  cases made : birth p.bytes with
  | none => rw [made] at born;cases born
  | some done =>
    obtain ⟨w,c,g,i,t,ready⟩ := created made
    have start : Origin p := by
      refine ⟨spread _,⟨w,c,g,i,t,ready,?_,?_⟩,TypedCtorBacked.Buffer.no_species⟩
      · rw [off];exact ready.returned
      · rw [on];exact ready.blocked
    exact ⟨start,limit,⟨proto,ctor⟩,TypedCtorBacked.copied (TypedCtorBacked.view admitted false) rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedCtorSubclass

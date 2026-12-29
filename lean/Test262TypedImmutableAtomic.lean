import Test262TypedImmutableAtomicRun

/-!
Conditional on the Immutable ArrayBuffers extension, the verified whole source has one of two observable paths. Every enrolled constructor is covered in each source mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedImmutableAtomic
open Values (Text Number)
open Objects (Heap ObjectId)
open Objects.TypedArrays (Element Witness Slots)
open Objects.TypedArrays.Immutable (Access World Transferred)
open GeneratorMeta (V unpack repack guarded)
open Assignments (ascii)
open AtomicAccess (Request Fault Location)
open TypedArrayFamily (Family Features Visits)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ verify p = true := by
  obtain ⟨ts,p,lexed,read,ran⟩ := ok
  exact ⟨ts,p,lexed,read,verify_iff.mpr ran⟩

theorem Pass.visits {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
      (enrolled p.op true true true).length = (if p.op = .notify then 2 else 12) ∧
      ∀ f16 i64 u64, ∀ e ∈ enrolled p.op f16 i64 u64, Ran p e := by
  obtain ⟨ts,p,lexed,read,ran⟩ := ok
  exact ⟨ts,p,lexed,read,roster _,fun a b c => TypedArrayFamily.visits_iff.mp (ran.visited a b c)⟩

end JsProof.Test262.TypedImmutableAtomic

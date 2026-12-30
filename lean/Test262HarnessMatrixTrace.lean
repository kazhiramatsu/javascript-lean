import Test262HarnessMatrixReset

/-!
Each checkDesc call carries its own trace of resets. No reference to a
previous call is read by the next one. The obj binding is overwritten
before the first verification and the key is the same in each row.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessMatrix
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (Frame Attribute)
open HarnessRestore (install verifyWith Probed)
open DescriptorScripts (readKey)

def run (b : Body) (d : ObjectId) (h : Store) : List Projection → Option Store
  | [] => some h
  | p::ps => do run b d (← step b d h p) ps

inductive Trace (b : Body) (d : ObjectId) : Store → List Projection → Store → Prop where
  | nil : Trace b d h [] h
  | cons : Step b d h p t → Trace b d t ps u → Trace b d h (p::ps) u

theorem traced {b d h ps u} (ok : run b d h ps = some u) : Trace b d h ps u := by
  induction ps generalizing h with
  | nil => cases ok; exact .nil
  | cons p ps ih =>
    rw [run] at ok
    obtain ⟨t,first,rest⟩ := unpack ok
    exact .cons (step_sound first) (ih rest)

def checkRow (b : Body) (r : Row) : Bool :=
  let (d,h) := beginRow b r
  (run b d h b.requests).isSome

def Checked (b : Body) (r : Row) :=
  ∃ d h u, beginRow b r = (d,h) ∧ Trace b d h b.requests u

theorem checked {b r} (ok : checkRow b r = true) : Checked b r := by
  unfold checkRow at ok
  cases e : run b (beginRow b r).1 (beginRow b r).2 b.requests with
  | some u => exact ⟨_,_,u,rfl,traced e⟩
  | none =>
    change (run b (beginRow b r).1 (beginRow b r).2 b.requests).isSome = true at ok
    rw [e] at ok
    cases ok

theorem every_request {b d h ps u} (trace : Trace b d h ps u) (p : Projection) (mem : p ∈ ps) :
    ∃ s t, Step b d s p t := by
  induction trace with
  | nil => cases mem
  | cons first _ ih =>
    cases mem with
    | head => exact ⟨_,_,first⟩
    | tail _ tail => exact ih tail

end JsProof.Test262.HarnessMatrix

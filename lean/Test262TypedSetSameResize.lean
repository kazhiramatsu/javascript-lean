import Test262TypedSetSameResizeRun
import Test262TypedSetRetryInspect
import ObjectResizableView

/-!
Number tests cover every allowed pair of resize outcomes. For the
BigInt fixture the certificate is diagnostic. Successful growth is
necessary as well as sufficient to proceed beyond the first assertion.
A second allocation failure is safe after a successful first resize.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSameResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Filled exactCell)
open ByteConversions (Column atIndex)
open DataViews (Bytes zeros)
open TypedSetCopy (Pair Contents slots load)
open TypedArrays.Transfer (Runs Copied remote rawOps rawCopy)
open Resizable (Block Resize)
open ForOf.Resize (scalar)
open TypedArrayResize (format)
open TypedSpan (Indexed)

structure Row (diagnostic : Bool) (p : Program) (e : Element) : Prop where
  limits : Limits p
  sizes : ∀ n, n ≤ p.maximum →
    DataViews.toIndex (.ofNat (n*e.bytes)) = .ok (n*e.bytes)
  constructed : ∀ id, Resizable.create id (view e)
    (block e p.initial.length p.maximum zeros) =
      some (record id e (block e p.initial.length p.maximum zeros))
  lookup : ∀ cap, TypedSetGate.Lookup ⟨e,0,none⟩ cap
  executions : ∀ le, ∃ h, Seed e le p.maximum p.initial h ∧
    (let b := block e p.initial.length p.maximum h
     Passes p e le b true ∧
       (diagnostic = false → Passes p e le b false) ∧
       (diagnostic = true → Denied p e le b ∧ ¬ Passes p e le b false))

theorem row {diagnostic half : Bool} {p : Program} {e : Element}
    (ok : verify diagnostic p = true) (active : e ∈ p.family.elements half) :
    Row diagnostic p e := by
  obtain ⟨_,limits,vm,bad,safe⟩ := checked ok active
  refine ⟨limits,fun _ small => DataViews.index_natural
    (Nat.le_trans (Nat.mul_le_mul_right e.bytes (Nat.le_trans small limits.max))
      (by cases e <;> decide)),fun i => (Resizable.full i 0 e _).1,
    TypedSetGate.lookup _,?_⟩
  intro le
  obtain ⟨h,start⟩ := seed vm.seed limits.small p.maximum le
  exact ⟨h,start,passes start.image limits vm true (by intro eq;cases eq),
    fun h => passes start.image limits vm false (fun _ => safe h),
    fun h => first_mismatch start.image limits (bad h)⟩

def Passed (diagnostic : Bool) (p : Program) :=
  p.family = family diagnostic ∧ TypedSetRetry.Header ∧
  ∀ f : Features, f.direct = [.passthrough] ∧
    ∀ half, Visits (Row diagnostic p) (p.family.elements half)

theorem verified {diagnostic : Bool} {p : Program}
    (ok : verify diagnostic p = true) : Passed diagnostic p := by
  have expected := (of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1
  exact ⟨expected,TypedSetRetry.header,fun f =>
    ⟨f.only_passthrough,fun _ => TypedArrayFamily.visits_iff.mpr fun _ a => row ok a⟩⟩

def Pass (diagnostic strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed diagnostic p

theorem passBoth {diagnostic : Bool} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify diagnostic p = true) (mode : Bool) : Pass diagnostic mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSetSameResize

import Test262TypedOwnResizeRun

/-!
Only the passthrough factory survives the script's explicit allow-list.
The host must expose resizable buffers. The ordinary harness and both
Float16 feature configurations are otherwise independent of resources.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Keys (plan emit)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open IteratorResize (Region)
open Resizable (Block)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat)
open Assignments (ascii)

structure Passed (p : Program) : Prop where
  factories : ∀ flags : Features, flags.direct = [.passthrough]
  execute : ∀ half, Visits (Started p) (Family.numeric.elements half)

theorem verified {p : Program} (ok : verify p = true) : Passed p :=
  ⟨Features.only_passthrough,fun _ => TypedArrayFamily.visits_iff.mpr fun e _ => started ok e⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedOwnResize

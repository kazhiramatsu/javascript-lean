import Test262TypedCtorCopyRun
import Test262TypedSetContent

/-!
Both helper axes follow the pinned factory-major order. In the
cross-content test, the source variable has a single allocation
per outer visit and that allocation is used by all inner visits.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits address)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open TypedArrays.Construction (Geometry Initialized)
open TypedArrays.Species (big)
open TypedSpeciesDestination (zero zero_filled)
open DataViews (Bytes zeros)
open KeyedTable.Read (take word datum Reader Atom)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open TypedCtorProto.Read (small ending)

open TypedCtorNew (options)
open TypedSetContent (Roster roster)

def opposite (family : Family) : Family :=
  if family = .big then .numeric else .big

def Program.nested (p : Program) :=
  match p.donor with
  | .opposite => true
  | _ => false

def targets (p : Program) (half : Bool) (e : Element) : List Element :=
  if p.nested then (opposite p.family).elements half else [e]

def verify (p : Program) :=
  decide (p.count ≤ 4096) &&
  (p.family.elements true).all fun e => (targets p true e).all (check p e)

def Visit (p : Program) (flags : Features) (half le : Bool) (e : Element) (f : Factory) :=
  SourceReady p e f le ∧
    Roster (fun d _ => Verified p e f le d) (targets p half e) (options p.nested flags)

def Passed (p : Program) :=
  ∀ flags : Features, (p.via = true → flags.immutable = false) → ∀ half le,
    Roster (Visit p flags half le) (p.family.elements half) (options p.via flags)

theorem lift {a : Family} {e : Element} {half : Bool} (member : e ∈ a.elements half) :
    e ∈ a.elements true :=
  (a.admitted e true).mpr ⟨((a.admitted e half).mp member).1,.inl rfl⟩

theorem target_lift {p : Program} {e d : Element} {half : Bool}
    (member : d ∈ targets p half e) : d ∈ targets p true e := by
  unfold targets at member ⊢
  cases kind : p.nested <;> rw [kind] at member
  · exact member
  · exact lift member

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,Values.checked_all] at ok
  intro flags off half le
  refine roster fun e selected f member => ?_
  have sourceOK := prepared ok.1 e off member le
  refine ⟨sourceOK,roster fun d hit _ _ => ?_⟩
  have inside := ok.2 e (lift selected)
  rw [Values.checked_all] at inside
  exact verified sourceOK (inside d (target_lift hit))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩
end JsProof.Test262.TypedCtorCopy

import Test262TypedWindowInvoke

/-!
The complete ordered helper run under the observed mutable-only host.
The unfiltered Test262 helper would include a different factory on hosts
that provide transferToImmutable. Such worlds require another proof.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Window (Method Request Span Bound)
open TypedArrays.Species (Arguments Produced Sufficient)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedSpeciesDefault (fresh returned produced)


open TypedRange (Sequence sequence)

structure Environment (flags : Features) : Prop where
  mutable : flags.immutable = false

theorem mutableOnly {flags : Features} (env : Environment flags) :
    flags.factories = factories .mutable flags := by
  obtain ⟨i,r,b⟩ := flags
  obtain ⟨none⟩ := env
  change b = false at none
  subst b
  cases i <;> cases r <;> rfl

def Roster (k : Family) (visit : Element → Factory → Prop) :=
  ∀ flags : Features, Environment flags → ∀ half, Sequence
    (fun f => Visits (visit · f) (k.elements half)) flags.factories

theorem roster {k : Family} {visit : Element → Factory → Prop}
    (every : ∀ (flags : Features) half, ∀ e ∈ k.elements half,
      ∀ f ∈ factories .mutable flags, visit e f) : Roster k visit := by
  intro flags env half
  rw [mutableOnly env]
  exact TypedRange.roster every flags half

def verify (p : Program) :=
  !p.rows.isEmpty && (p.input.sample.check && decide (p.input.cells.length ≤ 10)) &&
    p.rows.all (Row.check p.input p.bindings)

structure Passed (p : Program) : Prop where
  nonempty : p.rows ≠ []
  run : Roster p.input.family (fun e f => ∀ le, ∃ mem,
    TypedArrayIndex.Prepared p.input.sample e f le mem ∧
      Sequence (Successful p.input p.bindings e f le mem) p.rows)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨first,condition⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨nonempty,checks⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨sample,limit⟩ := Bool.and_eq_true_iff.mp checks
  refine ⟨?_,roster (fun flags half e kind f maker le => ?_)⟩
  · intro empty
    rw [empty] at nonempty
    cases nonempty
  · obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared (flags:=flags) (half:=half)
      (f:=f) (k:=e) sample kind maker le
    exact ⟨mem,ready,sequence fun r hit =>
      successful ready (of_decide_eq_true limit) ((checked_all _ _).mp condition r hit)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedWindow

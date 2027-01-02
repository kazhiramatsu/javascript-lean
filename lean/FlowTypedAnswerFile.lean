import FlowTypedAnswerBatch

/-! Source-bound helper roster with a concrete program at every
factory, element kind, byte order and seed. The mutable-only boundary
is exactly that of the existing certificate. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswerComposition
open TypedAnswer
open TypedArrayStates (Layout target targetId callbackId)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.ArrayCallback (Trail)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open ByteConversions (Column)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {t : Trial} {xs : Column} {out : Trail Nat} {a : Snapshot}
  {e : Element} {le : Bool} {f : Factory} {mem : Bytes} {l : Layout} {n : Nat}
  {b : TypedAnswer.Batch} {k : Family}
open TypedTransferPlans (Direct direct_iff)
variable {p : TypedAnswer.Program}

def Checked (p : TypedAnswer.Program) :=
  p.tasks.isEmpty = false ∧ ∀ flags : Features, flags.immutable = false → ∀ half le,
    Direct (fun _ e => Flow.Series.compile (start e) p.tasks)
      (fun f e => ∀ b ∈ p.tasks, Trials p.family f e le b)
      (p.family.elements half) flags.factories

theorem checked_iff : Checked p ↔ TypedAnswer.Passed p := by
  constructor
  · rintro ⟨live,all⟩
    refine ⟨live,?_⟩
    intro flags guard half le
    rw [each_iff]
    exact (direct_iff (fun _ _ => series_iff)).mp (all flags guard half le)
  · intro old
    refine ⟨old.present,?_⟩
    intro flags guard half le
    exact (direct_iff (ok:=fun f e =>
      TypedSpan.Every (fun b => TypedAnswer.Done b p.family e f le) p.tasks)
      (fun _ _ => series_iff)).mpr (each_iff.mp (old.all flags guard half le))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedAnswer.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedAnswer.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedAnswerComposition

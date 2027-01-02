import FlowTypedFilterOrderVisit

/-! For each mutable factory the VM validates each receiver before
dispatch. The getter observes the actual number of callbacks. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterOrderComposition
open TypedFilterOrder
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element Witness)
open TypedSpeciesDefault (fresh)
open Flow.Linear (Code effect require require_iff)
open DataViewFlow (Trace)
open TypedCallbackCount (source)
variable {p : TypedFilterOrder.Program} {k : Element} {f : Factory} {le symbol : Bool}
  {mem : Objects.DataViews.Bytes} {fam : Family} {w : Witness} {i n : Nat}
open TypedAnswerComposition (validate each_iff)
open TypedTransferPlans (Direct direct_iff)

def entry (p : TypedFilterOrder.Program) (f : Factory) (k : Element) :=
  let q := (source p.family p.n).request
  validate (q.layout k f) (q.capacity k)

theorem entry_iff :
    (Trace (entry p f k) () () () ∧ Executed p k f le) ↔ Completed p k f le := by
  refine ⟨fun x => executed_iff.mp x.2,?_⟩
  intro old
  have exec := executed_iff.mpr old
  exact ⟨exec.2.1.2.2,exec⟩

def Checked (p : TypedFilterOrder.Program) :=
  ∀ flags : Features, flags.immutable = false → ∀ half le,
    Direct (entry p) (fun f e => Executed p e f le) (p.family.elements half) flags.factories

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,Passed]
  refine forall_congr' fun flags => forall_congr' fun _ =>
    forall_congr' fun half => forall_congr' fun le => ?_
  rw [each_iff]
  exact direct_iff fun _ _ => entry_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedFilterOrder.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedFilterOrder.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedFilterOrderComposition

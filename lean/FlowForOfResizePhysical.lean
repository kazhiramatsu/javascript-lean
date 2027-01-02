import FlowForOfResizeChecks

/-!
The physical client runs a scenario against actual bytes. Plain
iterations use and preserve a shared block. A mutating case gets a
private seed and returns its backing store only as a local result. All
tests compare the final list and count to the independently computed
completion, including on the exceptional path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfResizeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Objects.Resizable (Block)
open ForOf (Scalar Exit Pull Final)
open ForOf.Resize (Scenario start due completion)
open ForOfComposition (Execution Models Actions execute execute_eq)
variable {p : Scenario} {s t : World} {e : Element} {b k : Block}
  {n i : Nat} {r : Final World} {le : Bool}
open ForOf.Resize (Visits Ready Effect Seed initial array scalar load observed)
open TypedResizeComposition (adjust adjust_iff)
open TypedArrayResize (format)
open ForOf.Resize (check checkAt accepted Measured Confirmed constructors kinds)
variable {ps : ForOf.Resize.Program}

open Objects.DataViews (zeros)

def verify (p : Scenario) (e : Element) (le : Bool) (expected : World) : Code Block Unit :=
  (rounds p e le expected.index (ForOf.Resize.start e)).bind fun actual =>
    require (actual = expected) (.done ())

theorem verify_iff :
    Trace (verify p e le t) b () k ↔
      Visits p e le t.index (ForOf.Resize.start e) b t k := by
  rw [verify,bind_iff]
  constructor
  · rintro ⟨actual,mid,tr,done⟩
    obtain ⟨rfl,last⟩ := require_iff.mp (Flow.VM.execution_iff.mp done)
    cases last
    exact rounds_iff.mp tr
  · intro h
    exact ⟨t,k,rounds_iff.mpr h,Flow.VM.execution_iff.mpr (require_iff.mpr ⟨rfl,.done⟩)⟩

theorem ready {h u : Bytes} (proof : Measured p e r n)
    (built : Trace (seed e le 10) h () u) :
    ∃ b, Trace (verify p e le r.state) (initial e u) () b ∧ Ready e le r.state b ∧
      (if p.request.isSome then Trace (adjust 0 (p.after e) true) (initial e u) true b
       else b = initial e u) := by
  obtain ⟨_,_,_,_,index,_,physical⟩ := proof
  subst n
  obtain ⟨k,visits,image,transfer⟩ := physical le h u (seed_projection built)
  refine ⟨k,verify_iff.mpr visits,image,?_⟩
  cases req : p.request.isSome with
  | false => rw [req] at transfer;exact transfer
  | true => rw [req] at transfer;exact adjust_iff.mpr transfer

def physical (p : Scenario) (e : Element) (le : Bool) (expected : World) : Code Block Unit :=
  match p.request with
  | none => verify p e le expected
  | some _ =>
    (isolate zeros (seed e le 10)).bind fun pair =>
      (isolate (initial e pair.2) (verify p e le expected)).bind fun _ => .done ()

theorem physical_preserves (tr : Trace (physical p e le t) b () k) : b = k := by
  rw [physical] at tr
  cases req : p.request with
  | none =>
    rw [req] at tr
    exact ((verify_iff.mp tr).shared req).symm
  | some =>
    rw [req] at tr
    obtain ⟨⟨_,_⟩,m,first,tail⟩ := bind_iff.mp tr
    obtain ⟨⟨_,_⟩,u,second,last⟩ := bind_iff.mp tail
    exact (isolate_trace.mp first).2.trans ((isolate_trace.mp second).2.trans (done_iff.mp last).2)

theorem physical_trace {h u : Bytes} (proof : Measured p e r n)
    (built : Trace (seed e le 10) h () u) :
    Trace (physical p e le r.state) (initial e u) () (initial e u) := by
  rw [physical]
  cases req : p.request with
  | none =>
    obtain ⟨_,tr,_,effect⟩ := ready proof built
    rw [req] at effect
    change _ = initial e u at effect
    cases effect
    exact tr
  | some requested =>
    obtain ⟨fresh,writes,_⟩ := seeded e le zeros (Nat.le_refl 10)
    obtain ⟨endBlock,tr,_⟩ := ready proof writes
    exact bind_iff.mpr ⟨((),fresh),_,isolate_trace.mpr ⟨writes,rfl⟩,
      bind_iff.mpr ⟨((),endBlock),_,isolate_trace.mpr ⟨tr,rfl⟩,done_iff.mpr ⟨rfl,rfl⟩⟩⟩

end JsProof.Test262.ForOfResizeComposition

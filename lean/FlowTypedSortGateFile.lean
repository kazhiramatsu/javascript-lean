import FlowTypedSortGateEntry
import FlowTypedSameStorage
import FlowTypedTransferDirect

/-! Separate invalid comparator calls from a valid comparator that
throws on its first call. Preserve the conditional factory roster of
the original source, including whether immutable inputs were excluded. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortGateComposition
open TypedSortGate
open TypedArrayFamily (Factory Features)
open Objects.TypedArrays (Element Capacity)
open TypedArrayStates (Layout target)
open ByteConversions (Column)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {e : Element} {f : Factory} {le copy : Bool} {l : Layout} {c : Capacity}
  {n : Nat} {xs : Column} {x : Candidate} {p : TypedSortGate.Program}
open TypedFill (Initialized initialized_iff)
open TypedStorage (Allocated allocated_iff Indexed indexed_iff)
open TypedTransferPlans (Direct direct_iff)
variable {mem : Objects.DataViews.Bytes}

def ChecksFlow (p : TypedSortGate.Program) (f : Factory) (le : Bool) (e : Element)
    (mem : Objects.DataViews.Bytes) :=
  let l := p.sample.request.layout e f
  let cap := Capacity.live (p.sample.request.capacity e)
  match p.op with
  | .bad copy items => items ≠ [] ∧ Rejected l cap copy items
  | .stop n =>
    Allowed l cap ∧ Allocated e p.input.length ∧
    Indexed (p.sample.record e f) le mem p.input ∧ Bounded p.input n

theorem checks_iff : ChecksFlow p f le e mem ↔ Checks p f le e mem := by
  unfold ChecksFlow Checks
  dsimp only
  cases p.op with
  | bad => exact and_congr Iff.rfl rejected_iff
  | stop =>
    exact (and_congr allowed_iff (and_congr allocated_iff
      (and_congr indexed_iff bounded_iff))).trans and_assoc

def make (p : TypedSortGate.Program) (le : Bool) (f : Factory) (e : Element) :=
  (TypedFill.prepare p.sample e f le).bind fun _ => .done ()

def Details (p : TypedSortGate.Program) (le : Bool) (f : Factory) (e : Element) :=
  ∃ mem, Initialized p.sample e f le mem ∧ ChecksFlow p f le e mem

theorem make_iff : (Trace (make p le f e) () () () ∧ Details p le f e) ↔ Proven p f le e := by
  constructor
  · rintro ⟨_,mem,init,action⟩
    exact ⟨mem,initialized_iff.mp init,checks_iff.mp action⟩
  · rintro ⟨mem,old,acts⟩
    have init := initialized_iff.mpr old
    refine ⟨?_,mem,init,checks_iff.mpr acts⟩
    obtain ⟨_,ran,_⟩ := init
    exact Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
      ⟨_,(),Flow.VM.execution_iff.mp ran,.done⟩)

def Verified (p : TypedSortGate.Program) :=
  ∀ flags : Features, p.eligible flags → ∀ half le,
    Direct (make p le) (Details p le) (p.family.elements half) (p.factories flags)

theorem verified_iff : Verified p ↔ Passed p := by
  unfold Verified Passed
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun le => direct_iff (ok:=fun f e => Proven p f le e) (fun _ _ => make_iff)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSortGate.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,verified_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,verified_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSortGate.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSortGateComposition

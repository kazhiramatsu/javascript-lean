import FlowTypedSetRetryAttempt
import FlowTypedSetGateLookup
import FlowTypedCtorNewData
import FlowTypedArrayVisits

/-! The helper's direct factories do not include immutable wrappers.
The successful and failed allocation outcomes are both required for
every element kind visited, with the fixed-length view created first. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetRetryComposition
open TypedSetRetry
open Objects.TypedArrays (Witness Element)
open TypedArrayStates (bufferId)
open TypedSetCopy (slots load)
open Objects.DataViews (Bytes)
open GeneratorMeta (V str)
variable {p : TypedSetRetry.Program} {a b : Witness} {n : Nat} {e : Element}
  {h : Objects.Heap Bytes} {r : Reason} {resources : Bool}
open Flow.Linear (Code require)
open DataViewFlow (Trace)
open Objects.DataViews (toIndex)
open TypedArrayFamily (Features Visits)
open TypedSetGateComposition (Linked linked_iff)
open TypedArrayFactoryComposition (required)
open TypedCtorNewComposition (expect expect_iff)
variable {half : Bool}

def size (n : Nat) : Code Unit Unit :=
  match toIndex (.ofNat n) with
  | .error _ => .blocked "invalid resize request"
  | .ok k => expect (k = n)

theorem size_iff : Trace (size n) () () () ↔ toIndex (.ofNat n) = .ok n := by
  rw [size]
  cases toIndex (.ofNat n) with
  | error => rw [Trace,Flow.VM.execution_iff]; constructor <;> intro bad <;> cases bad
  | ok => rw [expect_iff,Except.ok.injEq]

def setup (p : TypedSetRetry.Program) (e : Element) : Code Unit Unit :=
  require ((p.layout e).view.offset % e.bytes = 0) <|
    require ((p.layout e).view.offset ≤ p.count*e.bytes) <|
      require ((p.layout e).view.endOffset (p.count*e.bytes) ≤ p.count*e.bytes) <|
        size (p.after*e.bytes)

def Scenario (p : TypedSetRetry.Program) (e : Element) :=
  TypedSetCopy.Pair (p.src e) (p.dst e (p.block e)) p.count p.count ∧
  (∀ cap, Linked (p.layout e) cap) ∧ ∀ available, Attempt p e available

theorem row_iff : (Trace (setup p e) () () () ∧ Scenario p e) ↔ Row p e := by
  rw [setup,required,required,required,size_iff,Scenario]
  constructor
  · rintro ⟨⟨align,offset,last,size⟩,start,lookup,run⟩
    exact ⟨start,⟨align,offset,last⟩,fun cap => linked_iff.mp (lookup cap),size,
      fun ok => attempt_iff.mp (run ok)⟩
  · intro a
    exact ⟨⟨a.aligned.1,a.aligned.2.1,a.aligned.2.2,a.size⟩,a.start,
      fun cap => linked_iff.mpr (a.lookup cap),fun ok => attempt_iff.mpr (a.assertion ok)⟩

def Batch (p : TypedSetRetry.Program) (half : Bool) :=
  let kinds := p.family.elements half
  Trace (TypedArrayVisits.visit (setup p) kinds) () kinds () ∧ ∀ e ∈ kinds, Scenario p e

theorem batch_iff : Batch p half ↔ Visits (Row p) (p.family.elements half) := by
  unfold Batch
  dsimp only
  rw [TypedArrayVisits.visit_iff,and_iff_right rfl,TypedArrayFamily.visits_iff]
  exact ⟨fun ⟨run,side⟩ e m => row_iff.mp ⟨run _ m,side _ m⟩,
    fun all => ⟨fun e m => (row_iff.mpr (all e m)).1,fun e m => (row_iff.mpr (all e m)).2⟩⟩

def Checked (p : TypedSetRetry.Program) :=
  Ready ∧ ∀ f : Features, f.direct = [.passthrough] ∧ ∀ half, Batch p half

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,Passed,ready_iff]
  exact and_congr Iff.rfl (forall_congr' fun _ => and_congr Iff.rfl (forall_congr' fun _ => batch_iff))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSetRetry.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSetRetry.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSetRetryComposition

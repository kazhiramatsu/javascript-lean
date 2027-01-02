import FlowTypedSliceAliasView
import FlowTypedRangeMove
import FlowTypedCallbackInit
import FlowTypedSetCopyRead

/-! In the overlapping slice, read each byte from the live array.
Verify both the mutated source and the longer result, including the
untouched cell at its end. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceAliasComposition
open TypedSliceAlias
open TypedSpecies (sourceBuffer resultId customId original selection)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open TypedWindowComposition (find find_iff)
variable {p : TypedSliceAlias.Program} {e : Element} {f : Factory} {le : Bool} {m : Bytes}
open TypedFill (Initialized initialized_iff)
open TypedSetCopyComposition (read contents_iff)
open TypedCtorNewComposition (expect expect_iff)
open TypedTransferPlans (Direct direct_iff)
open Objects.TypedArrays.Transfer (position Octets)
open Objects.TypedArrays.Window (Forward forward)
open Flow.TypedRanges (Moves ascending)
open Flow.TypedTransfer (moves)
open TypedWindow (rebase)

theorem forward_iff {src dst : Octets} {h t : Bytes} {n : Nat} :
    Moves (moves src dst none n) h t ↔ Forward src dst h n t := by
  rw [Moves,Flow.Linear.store_trace,ascending,Option.some.injEq]
  exact ⟨fun eq => eq ▸ forward src dst h n,fun ok => ok.unique.symm⟩

def Run (p : TypedSliceAlias.Program) (e : Element) (f : Factory) (le : Bool) (m : Bytes) :=
  let w := original p.input e f
  Initialized p.input.sample e f le m ∧ Call p e f ∧
    Moves (moves (position w.view cut.first) (position (dst e f).view 0) none
      (cut.count*e.bytes)) (rebase m) (TypedSliceAlias.bytes e m) ∧
    Trace (expect ((dst e f).length = some p.expected.length)) () () () ∧
    Trace (read (dst e f) le (TypedSliceAlias.bytes e m) 0 p.expected) () () () ∧
    Trace (read w le (TypedSliceAlias.bytes e m) 0 p.sourceAfter) () () ()

theorem run_iff :
    (Trace (find e .slice) () () () ∧ Run p e f le m) ↔ Execution p e f le m := by
  unfold Run
  dsimp only
  rw [initialized_iff,forward_iff,expect_iff,contents_iff,contents_iff]
  constructor
  · rintro ⟨get,ready,call,copied,len,result,source⟩
    exact ⟨ready,call_iff.mp ⟨get,call⟩,copied,len,result,source⟩
  · intro ok
    obtain ⟨get,call⟩ := call_iff.mpr ok.invoke
    exact ⟨get,ok.ready,call,ok.moved,ok.observedLength,ok.observed,ok.changed⟩

theorem distinguishes (ran : Run p e f le m) (different : p.x1 ≠ p.x2) :
    (result e f le m).value 1 ≠ (p.input.sample.snapshot e f le m).value 2 :=
  rejects_frozen (initialized_iff.mp ran.1) different

def Conditions (p : TypedSliceAlias.Program) (f : Factory) (e : Element) :=
  ∀ le, ∃ mem, Run p e f le mem

theorem visit_iff :
    (Trace (find e .slice) () () () ∧ Conditions p f e) ↔
      ∀ le, ∃ mem, Execution p e f le mem := by
  constructor
  · rintro ⟨get,run⟩ le
    obtain ⟨m,ok⟩ := run le
    exact ⟨m,run_iff.mp ⟨get,ok⟩⟩
  · intro all
    obtain ⟨_,ok⟩ := all false
    refine ⟨(run_iff.mpr ok).1,fun le => ?_⟩
    obtain ⟨mem,hit⟩ := all le
    exact ⟨mem,(run_iff.mpr hit).2⟩

def Checked (p : TypedSliceAlias.Program) :=
  ∀ flags half, Direct (fun _ e => find e .slice) (Conditions p)
    (p.kind.elements half) (TypedArraySetup.factories .mutable flags)

theorem checked_iff : Checked p ↔ Passed p := by
  apply forall_congr'
  intro flags
  apply forall_congr'
  intro half
  rw [direct_iff (ok:=fun f e => ∀ le, ∃ mem, Execution p e f le mem) (fun _ _ => visit_iff)]
  exact (TypedTransferPlans.each (all:=TypedSpan.Every _) True.intro
    (fun _ _ => Iff.rfl) _).symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSliceAlias.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSliceAlias.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSliceAliasComposition

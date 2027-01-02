import FlowResizeFillOneObserve
import FlowResizeRangesWrites

/-! Recover the frame of the ordinary heap, current capacity and
the entire grown tail directly from the committed interval trace. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeFillOne
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABFillOne (layout receiver edit initial grown origin beforeWrite count scalar request)
open GeneratorMeta (num)
open IteratorSearch (start update)
variable {p : TypedRABFillOne.Program} {le : Bool}
open TypedArrayIndexComposition (descriptor)
open TypedRABFillOne (Tokens lexAll parse verify)

structure Run (p : TypedRABFillOne.Program) (le : Bool) : Prop where
  old : Trace (descriptor ((layout le).snapshot (origin p)) (.ofNat 0)) ()
    (some (.fresh (num p.oldZero))) ()
  result : ∃ t, Trace (ResizeRanges.write (layout le) (scalar p) 0 (count p))
    (beforeWrite p) () t ∧ Trace (observe ((layout le).snapshot t) 0 p.expected) () () ()

theorem run_iff : Run p le ↔ TypedRABFillOne.Run p le := by
  constructor
  · rintro ⟨old,t,committed,observed⟩
    have frame := ResizeRanges.frame committed
    refine ⟨seen_iff.mp old,t,ResizeRanges.writes_iff.mp committed,frame.1,frame.2.1,
      observed_iff.mp observed,?_⟩
    intro i ge
    apply ResizeRanges.outside committed
    rw [Nat.zero_add]
    exact .inr (Nat.le_trans (Nat.min_le_left _ _) ge)
  · rintro ⟨old,t,writes,_,_,check,_⟩
    exact ⟨seen_iff.mpr old,t,ResizeRanges.writes_iff.mpr writes,observed_iff.mpr check⟩

def Checked (p : TypedRABFillOne.Program) :=
  Setup p ∧ p.expected.length = p.changed ∧ ∀ le, Run p le

theorem checked_iff : Checked p ↔ TypedRABFillOne.Passed p :=
  and_congr setup_iff (and_congr Iff.rfl (forall_congr' fun _ => run_iff))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABFillOne.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRABFillOne.passBoth bind comment lex read checked mode)

end JsProof.Test262.ResizeFillOne

import Test262SmTypedForeignShield

/-!
Exact allocation count per donor and preservation of the foreign graph in all ten constructor calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedForeign
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key str flag num unpack repack guarded ascii)
open TypedArrays (Witness Element)
open TypedArrays.Species (big)
open TypedArrays.Construction (Initialized)
open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (Copied lane)
open TypedCtorCopy (destination readAt Converted)
open TypedArrayIndex (Filled region converted exactCell Snapshot)
open TypedArrayResize (format)
open ByteConversions (atIndex)
open DataViews (Bytes)
open SmTypedShell (Ctor roster Group)
open FunctionNew (Store deny)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open SmSuperSpread (number)


open SmTypedClone (Here)
open TypedCtorCopy (LengthRead measured)

def Next (k : Kind) (c : Ctor) (h t : Store) :=
  Copy k h.nodes.length c h t ∧ LengthRead c.element 0

structure Row (k : Kind) (msg : Text) (t : Store) : Prop where
  donor : ∀ le, ∃ mem, TypedCtorNew.Made k.source .int32 .passthrough le mem
  character : k.source.shared = decide (k = .shared)
  getter : LengthRead .int32 0
  installed : Installed k
  before : Rejects (ready k) msg
  step : SmTypedShell.Loop .native (Next k) (ready k) t
  count : t.nodes.length = (ready k).nodes.length + 10
  frame : ∀ i o, (ready k).node i = some o → t.node i = some o
  after : Rejects t msg

-- A finite family of native constructors with any input and one fresh
-- result buffer per call. Quantify over an arbitrary starting graph.
theorem batch (p : Ctor → Store → Store → Prop) (start : Store) (present : Here start)
    (generate : ∀ c ∈ roster .native, ∀ h, Here h → ∃ t, p c h t ∧
      t.nodes.length = h.nodes.length + 1 ∧
      ∀ i o, h.node i = some o → t.node i = some o) :
    ∃ t, SmTypedShell.Loop .native p start t ∧
        t.nodes.length = start.nodes.length + 10 ∧
        ∀ i o, start.node i = some o → t.node i = some o := by
  have make : ∀ cs : List Ctor, (∀ c ∈ cs, c ∈ roster .native) →
      ∀ h, Here h → ∃ t, SmTypedLoop.Visits p cs h t ∧
        t.nodes.length = h.nodes.length + cs.length ∧
        ∀ i o, h.node i = some o → t.node i = some o := by
    intro cs
    induction cs with
    | nil => exact fun _ s _ => ⟨s,.done,rfl,fun _ _ link => link⟩
    | cons c cs ih =>
      intro eligible s good
      obtain ⟨v,step,grows,kept⟩ := generate c (eligible c (.head _)) s good
      obtain ⟨t,later,size,frame⟩ :=
        ih (fun x hx => eligible x (.tail _ hx)) v (kept _ _ good)
      refine ⟨t,.more step later,?_,fun i o link => frame _ _ (kept i o link)⟩
      rw [size,grows,List.length_cons,Nat.add_right_comm,Nat.add_assoc]
  obtain ⟨t,walk,size,fixed⟩ := make _ (fun _ member => member) start present
  exact ⟨t,SmTypedShell.loop_iff.mpr walk,size,fixed⟩

theorem row (k : Kind) (msg : Text) : ∃ t, Row k msg t := by
  have good := setup k
  have make : ∀ c ∈ roster .native, ∀ h, Here h → ∃ t, Next k c h t ∧
      t.nodes.length = h.nodes.length + 1 ∧
      ∀ i o, h.node i = some o → t.node i = some o := by
    intro c member h here
    have copy := once (k:=k) member here
    exact ⟨_,⟨copy,measured _ _⟩,copy.fresh.grows,copy.fresh.kept⟩
  obtain ⟨t,walk,size,fixed⟩ := batch _ _ good.here make
  exact ⟨t,initialized k,(origin k).1,measured _ _,good,rejects good.after msg,walk,size,
    fixed,rejects (fixed _ _ good.after) msg⟩

end JsProof.Test262.SmTypedForeign

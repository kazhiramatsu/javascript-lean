import Test262SmTypedWrapGlobal
import Test262SmTypedForeignRows

/-!
Three ordered execution routes. Each source constructor invokes all ten concrete destinations on a threaded buffer graph. Each local or foreign poisoning cycle passes its installed store through the copy and then restores the saved descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedWrap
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


open TypedArrayStates (targetId)
open SmTypedClone (Each record Accepted Here Born FromCells)
open TypedCtorNew (parent fresh view)
open Attributes (stable poisoned Switched cycle)

def createView (e : Element) (h : Store) : Option (EvalResult.Completion × Store) :=
  let (i,t) := h.allocate (fresh e)
  some (.normal (.object i),t)

def Formed (p : Program) (e : Element) :=
  Generated p e ∧
  Executed (p.interpolated.code e) (fun t => decide (literal e.name t = some (p.items,[])))
    (createView e) (parent e) (.object targetId) (view e) ∧
  ∀ le mem, TypedCtorNew.Projected e ⟨record e p.input,le,mem⟩

theorem formed {p e} (ok : Generated p e) : Formed p e := by
  obtain ⟨ts,lexed,derived,expr⟩ := ok.executed
  refine ⟨ok,?_,fun le mem => TypedCtorNew.projected _ _ rfl⟩
  intro caller
  apply executes (v:=.normal (.object targetId)) caller
  · exact ⟨ts,lexed,derived,decide_eq_true expr⟩
  · change some (EvalResult.Completion.normal (.object ((parent e).allocate (fresh e)).1),view e) = _
    rw [TypedCtorNew.placed]

inductive Phase where
  | plain | localTrap | foreignTrap

def Phase.generated : Phase → Bool
  | .localTrap => false
  | _ => true

-- The path through the intrinsic constructor has no buffered calls to
-- either species getter. The control store remains unchanged during the
-- slot-only copy. The actual source and destination byte witnesses are
-- independent of this projection.
structure During (p : Program) (a b : Ctor) (h t env after : Store) : Prop where
  src : SmTypedShell.Bound a
  dst : SmTypedShell.Bound b
  cells : FromCells a.element b.element p.input
  allocated : Born (record a.element p.input) b.element h t
  unchanged : after = env

inductive Transition (p : Program) (a b : Ctor) (h t : Store) : Phase → Prop where
  | plain : During p a b h t Attributes.initial Attributes.initial → Transition p a b h t .plain
  | localTrap : Switched stable 7 poisoned → Attributes.Blocked p.message →
      During p a b h t poisoned poisoned → Switched poisoned 5 stable →
      Transition p a b h t .localTrap
  | foreignTrap : Evaluated p → Globals.Bound → Switched stable 7 poisoned →
      Attributes.Blocked p.message → During p a b h t poisoned poisoned →
      Switched poisoned 5 stable → Transition p a b h t .foreignTrap

def One (p : Program) (kind : Phase) (a b : Ctor) (h t : Store) := Transition p a b h t kind
def Donor (p : Program) (kind : Phase) (a : Ctor) :=
  SmTypedInput.Prepared a.element p.input p.input ∧
  (kind.generated = true → Formed p a.element) ∧
  ∀ h, Here h → ∃ t : Store, SmTypedShell.Loop .native (One p kind a) h t ∧
    t.nodes.length = h.nodes.length + 10 ∧
    ∀ i o, h.node i = some o → t.node i = some o

theorem donor_step {p a} (ok : Checked p) (hit : a ∈ roster .native) (kind : Phase) :
    Donor p kind a := by
  refine ⟨ok.numbers.prepared (SmTypedClone.numeric hit).1,fun _ => formed (ok.names a hit),?_⟩
  intro h here
  apply SmTypedForeign.batch _ h here
  intro b mem store active
  have constructed := SmTypedClone.constructed ok.numbers hit mem
  have born := SmTypedClone.born constructed.shape active
  have operation : ∀ env : Store, During p a b store (store.allocate TypedCtorCopy.buffer).2 env env :=
    fun _ => ⟨SmTypedShell.bound _,SmTypedShell.bound _,constructed,born,rfl⟩
  have c := cycle p.message
  refine ⟨_,?_,born.grows,born.kept⟩
  unfold One
  cases kind with
  | plain => exact .plain (operation _)
  | localTrap => exact .localTrap c.enter c.wouldThrow (operation _) c.restore
  | foreignTrap =>
    exact .foreignTrap (evaluated ok) Globals.bindings c.enter c.wouldThrow (operation _) c.restore

theorem phase {p} (ok : Checked p) (kind : Phase) :
    Each .native (Donor p kind) :=
  SmTypedClone.each_iff.mpr (fun _ h => donor_step ok h kind)

end JsProof.Test262.SmTypedWrap

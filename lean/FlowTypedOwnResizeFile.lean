import FlowTypedOwnResizeSchedule
import FlowTypedOwnDirect
import FlowTypedGetterView
import FlowTypedSetStoreHistory

/-! Perform view creation in the helper loop. Check the original
shape and every subsequent observation for all host outcomes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnResizeComposition
open TypedOwnResize
open Objects.TypedArrays (Witness Element)
open Objects.Resizable (Block)
open TypedArrayFamily (Family Features)
open Values (Text)
open DataViewFlow (Trace)
open Flow.Linear (Code machine)
variable {w : Witness} {e : Element} {b : Block} {s : Text}
  {p : TypedOwnResize.Program} {has fixed : Bool} {cs : List Change}
open TypedResizeComposition (openView open_iff)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedGetter (Exact)
open TypedGetterComposition (Metadata width_iff)
open Objects.Resizable (create_iff)

def openFirst (p : TypedOwnResize.Program) (e : Element) :=
  let window := region p.fixed
  assertResult (openView IteratorResize.owner (window.view e) (first e))
    (window.record e (first e))

def Obligations (p : TypedOwnResize.Program) (e : Element) :=
  Metadata e "BYTES_PER_ELEMENT" (TypedArrayBrands.number e.bytes) ∧
  Exact e.bytes ∧ (p.fixed = true → Exact 2) ∧ Exact (e.bytes*4) ∧ Exact (e.bytes*5) ∧
  Tested p.has ((region p.fixed).record e (first e)) p.initial ∧
  Paths p.has p.fixed e (first e) p.initial p.changes

theorem started_iff :
    (Trace (openFirst p e) () () () ∧ Obligations p e) ↔ Started p e := by
  rw [openFirst,assert_iff,open_iff,create_iff]
  exact ⟨fun ⟨create,u,o,l,i,m,r,a⟩ =>
      ⟨width_iff.mp u,o,l,i,m,create,tested_iff.mp r,paths_iff.mp a⟩,
    fun ok => ⟨ok.created,width_iff.mpr ok.unit,ok.offset,ok.length,ok.initial,ok.maximum,
      tested_iff.mpr ok.observed,paths_iff.mpr ok.executed⟩⟩

def Checked (p : TypedOwnResize.Program) :=
  TypedOwnComposition.Direct .numeric (openFirst p) (Obligations p)

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,TypedOwnComposition.direct_iff (goal:=Started p) (fun _ => started_iff)]
  exact ⟨fun ⟨flags,run⟩ => ⟨flags,run⟩,fun ok => ⟨ok.factories,ok.execute⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedOwnResize.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedOwnResize.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedOwnResizeComposition

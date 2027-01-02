import FlowResizeLocateScan
import FlowResizeStableTyped
import FlowTypedRangeLookup
import FlowTypedArrayFactoryBuild

/-! Resolve the actual entry before invoking its typed operation.
Only the entry point matching the original call may succeed. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeLocate
open IteratorResizeCallback (Memory initial concrete emitted cells)
open IteratorResize (Buffer Region Image owner)
open IteratorRegrow (Views)
open IteratorLocate (plan ops Call)
open Flow.Linear (Code machine effect require fetch isolate)
open Flow (Runs)
open Flow.Effect (Implements)
open Objects.Assign (lengthKey indexKey)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Offset truncate Method)
open Values (Number Datum Text)
open GeneratorMeta (V)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {e : Element} {le big raises : Bool} {r : Region} {b : Block} {s : Buffer}
  {vs : Views} {h t : Memory} {v : V} {val : Datum} {m : Method}
  {needle : Option Nat} {off : Option Number} {expected : Text}
open TypedRABLocate (Correct method)
open TypedRangeComposition (member Linked)
open TypedArrayFactoryComposition (followed)
variable {c : Call Nat}

def direct (r : Region) (s : Buffer) (big raises : Bool) : Call Nat → Code Unit Unit
  | .search m v n d => directSearch r s big m v n d raises
  | .join want => directJoin r s big want raises

theorem direct_iff (image : Image e le s b) (access : Available r s e le b) :
    Trace (direct r s (format e).big raises c) () () () ↔ Correct r s e b raises c := by
  cases c with
  | search => exact directSearch_iff image access
  | join => exact directJoin_iff image

def dispatch (r : Region) (s : Buffer) (e : Element) (raises : Bool) (c : Call Nat) :
    Code Unit Unit :=
  (member (method c).key (method c) e).bind fun _ => direct r s (format e).big raises c

def LinkedCall (r : Region) (e : Element) (b : Block) (c : Call Nat) :=
  Linked (method c).key (method c) ⟨e,r.offset * e.bytes,r.count⟩ (.live b.size)

theorem dispatch_iff (image : Image e le s b) (access : Available r s e le b) :
    (Trace (dispatch r s e raises c) () () () ∧ LinkedCall r e b c) ↔
      TypedRange.Lookup (method c).key (method c) ⟨e,r.offset * e.bytes,r.count⟩ (.live b.size) ∧
      Correct r s e b raises c := by
  have lookup := TypedRangeComposition.member_iff (name:=(method c).key) (m:=method c)
    (l:=⟨e,r.offset * e.bytes,r.count⟩) (cap:=.live b.size)
  rw [dispatch,followed,direct_iff image access]
  exact ⟨fun ⟨⟨get,ran⟩,link⟩ => ⟨lookup.mp ⟨get,link⟩,ran⟩,
    fun ⟨ok,ran⟩ => ⟨⟨(lookup.mpr ok).1,ran⟩,(lookup.mpr ok).2⟩⟩

end JsProof.Test262.ResizeLocate

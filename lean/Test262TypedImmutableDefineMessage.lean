import Test262TypedImmutableDefineJSON
import ObjectRegExpSearch
import Test262RegExpParse

/-!
Evaluate the non-global replace on a fresh, unmodified RegExp with
one numbered capture. The result is only used in the assertion message.
Spelling is derived from the *constructed* descriptor's creation order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection World)
open TypedArrayFamily (Family Features Visits)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView)
open ByteConversions (Column atIndex)
open ForOf.Resize (scalar)
open TypedImmutableGate (full Prepared Converted build prepare)
open Objects.Properties (Fields)
open Assign (indexKey)
open Assignments (ascii)
open TypedImmutableIndex (frozen)


def code := ((RegExpSyntax.literal pattern).map RegExpSyntax.Literal.code).getD
  ⟨.empty,0,false,false,false⟩

theorem compiled : RegExpSyntax.literal pattern = some ⟨code,[]⟩ ∧
    code.stateful = false ∧ code.captures = 1 := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

def render (s : Text) : RegExpCore.Result → Text
  | none => s
  | some hit => s.take hit.start.index ++ (hit.stop.slot 1).getD [] ++ hit.stop.rest

def Message (o : Object) (body : Text) : Prop :=
  Safe o ∧ RegExpSyntax.literal pattern = some ⟨code,[]⟩ ∧
  code.stateful = false ∧ code.captures = 1 ∧
  ∃ t hit, Members o o.creationOrder t ∧
    let json := [123] ++ t ++ [125]
    code.Selected json .posZero hit ∧ render json hit = body

theorem message (m : Mask) (d : Change) (b : Bool) {s : Text}
    (alt : Allowed (.primitive (.text s))) :
    ∃ body, Message (bag m d b s) body := by
  have ok := printable m d b alt
  obtain ⟨t,entries⟩ := listed ok _ (fun _ => id)
  let json := [123] ++ t ++ [125]
  let found := code.seek json .posZero
  exact ⟨render json found,ok,compiled.1,compiled.2.1,compiled.2.2,t,found,entries,
    RegExpCore.seek_iff.mp rfl,rfl⟩
end JsProof.Test262.TypedImmutableDefine

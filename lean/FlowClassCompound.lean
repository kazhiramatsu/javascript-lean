import FlowClassSuperStore
import FlowClassUpdate

/-! Read-modify-write uses a Location produced by GetValue. Neither
    the receiver nor the computed property name is evaluated again
    for a compound assignment or a prefix/postfix update. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.OrdinarySuper
open Objects (Heap ObjectId Key)
open Objects.Compound.Property (Hooks Expression)
open Objects.SuperRef (Pending Location)
open OrdinaryAccess (Dispatcher Dispatches)
open ObjectEffect (Code lift next atomic chain)
open Effect (Implements)

variable {S Q R : Type} {sys : System (Heap S) Q R}
    {ops : Hooks S} {fire : Dispatcher S Q R}
    {recv idx val : Code S Q R Objects.Value} {receiver index rhs : Expression S}
open Objects.Compound (Arithmetic Operator Binary)

def compounds (ops : Hooks S) (fire : Dispatcher S Q R) (strict : Bool)
    (home : ObjectId) (recv idx val : Code S Q R Objects.Value) (m : Arithmetic S) :
    AssignExpr.Parts S Q R Pending Location where
  resolve := resolve home recv idx
  read := readAt ops fire
  rhs _ := val
  apply := AssignExpr.calculate m
  write := write ops fire strict

theorem compound_parts (ok : Dispatches sys fire ops.calls)
    (got : Implements sys recv receiver) (keyed : Implements sys idx index)
    (right : Implements sys val rhs) (strict home m) :
    AssignExpr.Matches sys
      (Objects.SuperRef.compound ops strict home receiver index rhs
        (fun h op a b => Objects.Compound.calculate m op h a b))
      (compounds ops fire strict home recv idx val m) :=
  ⟨resolve_iff home got keyed,read_iff ok,fun _ => right,fun _ _ _ => AssignExpr.calculated,
    write_iff ok strict⟩

def updates (ops : Hooks S) (fire : Dispatcher S Q R) (strict : Bool)
    (home : ObjectId) (recv idx : Code S Q R Objects.Value) (m : Arithmetic S) :
    UpdateExpr.Parts S Q R Pending Location where
  resolve := resolve home recv idx
  read := readAt ops fire
  convert := AssignExpr.convert m .sub
  write := write ops fire strict

theorem update_parts (ok : Dispatches sys fire ops.calls)
    (got : Implements sys recv receiver) (keyed : Implements sys idx index)
    (strict home m sum) :
    UpdateExpr.Matches sys (Objects.SuperRef.update ops strict home receiver index m sum)
      (updates ops fire strict home recv idx m) :=
  ⟨resolve_iff home got keyed,read_iff ok,fun _ => AssignExpr.converted,write_iff ok strict⟩

end JsProof.Flow.OrdinarySuper

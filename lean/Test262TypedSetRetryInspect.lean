import Test262TypedSetRetryRead
import Test262IntrinsicTypeRules

/-!
Closed projections of the two globals used by typeof. The TypedArray
binding is provided by the pinned test harness. A separate lookup on
the actual concrete view is required for the transfer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetRetry
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Visits)
open KeyedTable.Read (Reader take word text)
open Assignments (ascii)
open IteratorResize.Read (nat)
open TypedArrayStates (Layout target targetId bufferId)
open TypedSetGate (secondary)
open TypedSetGate.Id (typedSrc)
open TypedSetCopy (slots load)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open DataViews (Bytes zeros)
open Resizable (Block)
open IntrinsicType (Resolves Observed)

def member (name : String) (id : Nat) := ({} : Object).put (key name) (.data (.object id) true false true)
def proto (id : Nat) := ({} : Object).put (key "prototype") (.data (.object id) false false false)
def global := (member "ArrayBuffer" 2).put (key "TypedArray") (.data (.object 1) true true false)

def initial : Heap Unit :=
  ⟨[global,proto 3,proto 4,member "set" 5,member "resize" 6,{},{}],()⟩

def callable (id : Nat) := decide (id = 1 ∨ id = 2 ∨ id = 5 ∨ id = 6)

def Header := TypedArrayBrands.resolve .prototype "set" = some TypedSetGate.method ∧
  Resolves initial 0 (.member "TypedArray" "set") (.object 5) ∧
  Observed initial callable .typeOf (.object 5) (str "function") ∧
  Resolves initial 0 (.member "ArrayBuffer" "resize") (.object 6) ∧
  Observed initial callable .typeOf (.object 6) (str "function")

theorem header : Header := by
  refine ⟨rfl,.member (i:=1) (j:=3) ?_ ?_ ?_,.typeOf rfl,
    .member (i:=2) (j:=4) ?_ ?_ ?_,.typeOf rfl⟩
  · exact IntrinsicOwn.reads (o:=global) (w:=true) (e:=true) (c:=false) rfl rfl
  · exact IntrinsicOwn.reads (o:=proto 3) (w:=false) (e:=false) (c:=false) rfl rfl
  · exact IntrinsicOwn.reads (o:=member "set" 5) (w:=true) (e:=false) (c:=true) rfl rfl
  · exact IntrinsicOwn.reads (o:=global) (w:=true) (e:=false) (c:=true) rfl rfl
  · exact IntrinsicOwn.reads (o:=proto 4) (w:=false) (e:=false) (c:=false) rfl rfl
  · exact IntrinsicOwn.reads (o:=member "resize" 6) (w:=true) (e:=false) (c:=true) rfl rfl
end JsProof.Test262.TypedSetRetry

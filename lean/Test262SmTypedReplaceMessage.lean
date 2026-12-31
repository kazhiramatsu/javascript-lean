import Test262SmTypedReplaceGate
import ObjectStringConversion

/-!
Account for eager message coercion in the fixed Test262 assert.throws helper. The rendering can vary, provided appending one space gives a representable string. The two inherited methods leave the class unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedReplace
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrays.Ranges (Ops)

open SmTypedLoop (Literal drain Visits Completed)
open SmTypedHook (Timing ops start last value)
open TryCatch (World)


-- The optional third argument is the class itself. In assert.js even
-- the successful path evaluates message += ' ' before the callback.
def messageBase : Heap (List Nat) :=
  let h : Heap (List Nat) := ⟨seed.nodes,[]⟩
  let o := ({ } : Object).put Conversion.valueOfKey (.data (.object 39) true false true)
  let f := ({prototype:=some 0} : Object).put Conversion.toStringKey (.data (.object 40) true false true)
  let h := (h.setNode 0 o).setNode 27 f
  ((h.allocate (GeneratorMeta.fn 27 "valueOf" 0)).2.allocate (GeneratorMeta.fn 27 "toString" 0)).2

def messageOps (rendering : Text) : Conversion.Operations (List Nat) :=
  ⟨fun h i k => Objects.get (fun _ _ _ t => (.typeError,t)) h i k (.object i) 3,
   fun _ m => decide (m = .object 39 ∨ m = .object 40),
   fun h m receiver args => match m,receiver,args with
     | .object 39,.object 35,[] => some (.normal receiver,{h with extra:=h.extra ++ [39]})
     | .object 40,.object 35,[] => some (.normal (.primitive (.text rendering)),{h with extra:=h.extra ++ [40]})
     | _,_,_ => none⟩

def message (s : Text) := s ++ [32]
def Padded (s : Text) :=
  messageBase.node 35 = some ctor ∧
  Conversion.Exotic.FromObject (messageOps s) 0 messageBase 35 none
    (.normal (.primitive (.text s)),{messageBase with extra:=[39,40]}) ∧
  Strings.allowed (message s) = true

theorem padded (s : Text) (fits : Text.Representable (message s)) : Padded s :=
  ⟨rfl,Conversion.Exotic.fromObject_iff.mp rfl,Strings.allowed_iff.mpr fits⟩

theorem class_message : Padded (ascii "class Err {}") := by
  apply padded
  exact Strings.allowed_iff.mp rfl

end JsProof.Test262.SmTypedReplace

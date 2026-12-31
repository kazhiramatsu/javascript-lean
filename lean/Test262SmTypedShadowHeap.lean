import Test262SmTypedViewCore
import ObjectDefineProperty
import Test262TypedIterCoreRun
import Test262TypedSetCopyRaw

/-!
Shadow the inherited length accessor with an own data descriptor or an own getter. In the latter case an ordinary read throws the TypeError constructor itself. Keep the length in the typed record independent of this property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedShadow
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot Classified fetch)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSet (config live built)
open SmTypedSeries (view cell)
open SmTypedDense (blank)
open TypedSetGate.Id (typedSrc)
open IteratorObjects (nextKey)
open Objects.Iteration

inductive Mask where
  | data (n : Nat)
  | poison
  deriving Lean.ToExpr

def slot := key "length"
def iterSlot := TypedArrayProperties.propertyKey .iterator
def iterId := (TypedIterCore.method .value).id

def Mask.fields : Mask → Objects.Object
  | .data n => {prototype:=some 0,properties:=[(key "value",.fresh (num n))]}
  | .poison => {prototype:=some 0,properties:=[(key "get",.fresh (.object 5))]}

def Mask.requested : Mask → Objects.Properties.Fields
  | .data n => {value:=some (num n)}
  | .poison => {getter:=some (some 5)}

def Mask.desc : Mask → Descriptor
  | .data n => .data (num n) false false false
  | .poison => .accessor (some 5) none false false

def Mask.out : Mask → Objects.Completion V
  | .data n => .normal (num n)
  | .poison => .throwValue (.object 4)

def holder : Objects.Object := {prototype:=some 2}
def inherited : Objects.Object :=
  {prototype:=some 0, properties:=[
    (slot,.accessor (some 6) none false true),
    (iterSlot,.data (.object iterId) true false true),
    hidden "values" (.object iterId) true]}
def iterProto (i : ObjectId) : Objects.Object :=
  {prototype:=some 0,properties:=[hidden "next" (.object i) true]}
def iterator : Objects.Object := {prototype:=some 9}
def remote : Objects.Object := {prototype:=some 12}
def shadow (m : Mask) := holder.put slot m.desc

-- IDs 9 and 12 are the two Array Iterator prototypes. Object 11 is
-- Array.prototype in the other realm. None of those objects is mutated.
def graph (m : Mask) (a b it : Objects.Object) : Store :=
  let z : Objects.Object := {}
  let top := [z,inherited,{prototype:=some 1},m.fields,fn 7 "TypeError" 1,
    fn 7 "get" 0,fn 7 "get length" 0,fn 0 "" 0,z,iterProto 10,fn 7 "next" 0,
    {properties:=[(iterSlot,.data (.object 15) true false true)]},
    iterProto 13,fn 7 "next" 0,remote,fn 7 "values" 0]
  let rest := top ++ List.replicate 19 z ++ [fn 7 "values" 0] ++ List.replicate 30 z
  ⟨rest ++ [{prototype:=some 0},a,it,b,{prototype:=some 0}],()⟩

def initial (m : Mask) := graph m holder holder iterator
def after (m : Mask) := graph m (shadow m) holder iterator
def donor (m : Mask) := graph m holder (shadow m) iterator

def inspect (i : Nat) (j : ObjectId) : Calls Unit := fun f v args h =>
  if f = 6 ∧ v = .object j ∧ args = [] then (.normal (num i),h)
  else if f = 5 ∧ v = .object j ∧ args = [] then (.throwValue (.object 4),h)
  else (.typeError,h)

def hooks : Objects.Properties.Hooks Unit := ⟨deny,fun _ i => i == 5⟩

structure Defined (m : Mask) (j : ObjectId) (s : Store) : Prop where
  ordinary : Classified slot .ordinary
  prior : ∀ n, Get (inspect n j) (initial m) j slot (.object j) 3
    (.normal (num n),initial m)
  descriptor : Objects.Properties.toDescriptor hooks (initial m) 2 (.object 3) =
    some (.normal m.requested,initial m)
  install : Objects.Properties.defineProperty .object hooks (initial m) 2 (.object j) slot (.object 3) =
    some (.normal (.object j),s)
  current : s.node j = some (shadow m)
  mask : (shadow m).own slot = some m.desc
  originalError : s.node 4 = some (fn 7 "TypeError" 1)
  ordinaryRead : ∀ n, Get (inspect n j) s j slot (.object j) 1 (m.out,s)

theorem defined (m : Mask) : Defined m targetId (after m) := by
  cases m <;> exact ⟨TypedArrayIndex.classified_iff.mp rfl,fun _ => get_iff.mpr rfl,
    rfl,rfl,rfl,rfl,rfl,fun _ => get_iff.mpr rfl⟩

theorem secondary (m : Mask) : Defined m typedSrc (donor m) := by
  cases m <;> exact ⟨TypedArrayIndex.classified_iff.mp rfl,fun _ => get_iff.mpr rfl,
    rfl,rfl,rfl,rfl,rfl,fun _ => get_iff.mpr rfl⟩

theorem Defined.read (ok : Defined m j s) (a : Snapshot) (id : a.record.id = j) (n : Nat) :
    fetch (inspect n j) a s slot (.object j) 1 = some (m.out,s) := by
  rw [TypedArrayIndex.ordinary_fetch ok.ordinary,id]
  exact get_iff.mp (ok.ordinaryRead n)

end JsProof.Test262.SmTypedShadow

import Test262SmTypedCoerceRead

/-!
On a live empty Int32Array, same-receiver [[Set]] invokes valueOf before deciding the write cannot commit. A descriptor conversion reads its fields, then [[DefineOwnProperty]] rejects the key independently of every possible value conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedCoerce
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


open Values (Number)
open SmClassMembers (same endCheck)
open SmStrictRebind (less)
open SmTargetCall (Rounds)
open TypedArrayWrite (Layout State)

open Objects.Properties (Fields)

def arg := Value.object 1
def holder : Object := ({prototype:=some 0} : Object).put Conversion.valueOfKey (.fresh (.object 2))
def fields := Fields.full (.fresh arg)

-- This independent descriptor projection is consulted only by
-- defineProperty. The other methods never receive its address.
def literal : Object := {prototype:=some 0,properties:=[
  (key "value",.fresh arg),(key "writable",.fresh (flag true)),
  (key "enumerable",.fresh (flag true)),(key "configurable",.fresh (flag true))]}

def heap (i : Nat) : Heap Nat := ⟨[{},holder,GeneratorMeta.fn 0 "valueOf" 0,literal],i⟩

def dispatch : Calls Nat := fun method receiver args h =>
  match method,receiver,args with
  | 2,.object 1,[] => (.normal (num 1),{h with extra := h.extra+1})
  | _,_,_ => (.typeError,h)

def ops : Conversion.Operations Nat :=
  ⟨fun h i k => Objects.get dispatch h i k (.object i) 2,
   fun _ v => decide (v = .object 2),
   fun h m receiver args => match m with
     | .object i => some (dispatch i receiver args h)
     | _ => none⟩

def support : Properties.Hooks Nat := ⟨dispatch,fun _ i => i == 2⟩

def cast : TypedArrayWrite.Primitive Nat := fun i s => do
  let (.normal (.primitive d),t) ← Conversion.Exotic.fromObject ops 0 s.heap i (some .number)
    | none
  pure (.normal d,{s with heap:=t})

def req := TypedArraySetup.Request.direct 0

def view (le : Bool) : Layout :=
  ⟨TypedArrayStates.targetId,(req.layout .int32 .passthrough).view,le⟩
def before (i : Nat) : State Nat := ⟨.live 0,DataViews.zeros,heap i⟩

theorem empty (i : Nat) (le : Bool) :
    TypedArraySetup.Built req .int32 .passthrough ∧
    ((view le).record (before i)).length = some 0 ∧
    ∀ j, ¬ TypedArrayIndex.Valid ((view le).record (before i)) .posZero j :=
  ⟨TypedArraySetup.built (flags:=⟨false,false,false⟩) rfl (.head _),rfl,
    TypedArrayWrite.invalid_iff.mp rfl⟩

structure Incremented (n i : Nat) : Prop where
  lookup : Get dispatch (heap i) 1 Conversion.valueOfKey arg 2 (.normal (.object 2),heap i)
  called : dispatch 2 arg [] (heap i) = (.normal (num 1),heap (i+1))
  numeric : Conversion.Exotic.FromObject ops 0 (heap i) 1 (some .number)
    (.normal (num 1),heap (i+1))
  increment : SmClassLoop.Advance i n

theorem incremented {n i} (live : i < n) (safe : n ≤ 2^53) : Incremented n i :=
  ⟨get_iff.mpr rfl,rfl,Conversion.Exotic.fromObject_iff.mp rfl,SmClassLoop.advance live safe⟩

structure Applied (n i : Nat) (le : Bool) : Prop where
  converted : Incremented n i
  write : TypedArrayWrite.ElementWrite cast (view le) (before i) .posZero arg
    (.normal true,before (i+1))
  set : TypedArrayWrite.setIndexed cast dispatch (view le) (before i) (key "0") arg
    TypedArrayStates.target = some (.normal true,before (i+1))

theorem applied {n i} (live : i < n) (safe : n ≤ 2^53) (le : Bool) : Applied n i le := by
  have changed : TypedArrayWrite.ElementWrite cast (view le) (before i) .posZero arg
      (.normal true,before (i+1)) :=
    .done (.scalar (d:=.number (.ofNat 1)) (t:=before (i+1)) rfl rfl)
      (.invalid (empty (i+1) le).2.2)
  exact ⟨incremented live safe,changed,TypedArrayWrite.indexed_iff.mpr
    ⟨.posZero,(TypedSearch.key_proof (i:=0) (by decide)).canonical,.same rfl changed⟩⟩

structure Declined (i : Nat) (le : Bool) : Prop where
  converted : Properties.Converts support 3 2 (heap i) {} Properties.order
    (.normal fields,heap i)
  define : ∀ arbitrary, TypedArrayWrite.defineIndexed arbitrary (view le) (before i)
    (key "0") fields = some (.normal false,before i)

theorem declined (i : Nat) (le : Bool) : Declined i le :=
  ⟨Properties.convert_iff.mp rfl,fun _ => TypedArrayWrite.define_iff.mpr
    ⟨.posZero,(TypedSearch.key_proof (i:=0) (by decide)).canonical,.invalid (empty i le).2.2⟩⟩

end JsProof.Test262.SmTypedCoerce

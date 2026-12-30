import Test262IntlLocaleLengthWrapper

/-!
The observational part of each accessor is an own array index addition
and a final length Set. The array starts dense and extensible with no
shadowing accessors at the two new indices. The wrapper must have the
original symbol slot, the correct ancestry and method identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Box
open SymbolPrototype (Slots World protoId Member)
open Assign (lengthKey indexKey)
open Arrays (element withLength fromNumber)
set_option exponentiation.threshold 4096

def push (h : World) (v : V) : Option World := do
  let o ← h.node listId
  let some (.data (.primitive (.number old)) true false false) := o.own lengthKey | none
  let n ← Arrays.asLength old
  guard (n < Arrays.maxLength)
  let .none ← search h listId (indexKey n) 3 | none
  let grown ← element o n true (indexKey n) (.full (.fresh v))
  let (true,after) ← fromNumber grown (n+1) true {value:=some (num (n+1))} (.ofNat (n+1)) | none
  return h.setNode listId after

def one := withLength (array.put (indexKey 0) (.fresh (str "length"))) 1 true
def two := withLength (one.put (indexKey 1) (.fresh (str "0"))) 2 true
def next := wrapper.setNode listId one
def complete := next.setNode listId two

def assertions (h : World) (self : V) : Option Unit := do
  guard (self ≠ primitive)
  let .object i := self | none
  let (.normal (.object 25),t) ← Objects.get reject h i Member.valueOf.key self 2 | none
  let .normal got := SymbolPrototype.call [] t .valueOf self [] | none
  guard (got = primitive)
  let (.normal (.object 37),u) ← Objects.get reject t symbolCtor hookKey (.object symbolCtor) 2 | none
  let (.normal true,_) ← HasInstance.run member u (.object symbolCtor) self | none
  return ()

def getterBody (id : ObjectId) (self : V) (args : List V) (h : World) : Option (Outcome Slots V) := do
  guard (args = [])
  assertions h self
  if id = 28 then return (.normal (num 1),← push h (str "length"))
  if id = 29 then return (.normal (str "en"),← push h (str "0"))
  none

def getter : Calls Slots := fun id self args h =>
  (getterBody id self args h).getD (.typeError,h)

structure Checked (h : World) : Prop where
  assertions : Box.assertions h boxed = some ()
  slot : SymbolPrototype.ThisSymbolValue h boxed symbolId
  valueOf : Get reject h boxedId Member.valueOf.key boxed 2 (.normal (.object 25),h)
  unbox : SymbolPrototype.call [] h .valueOf boxed [] = .normal primitive
  instanceOf : HasInstance.ResultOf member h (.object symbolCtor) boxed (.normal true,h)

theorem firstChecks : Checked wrapper :=
  ⟨by kernel_rfl,installed.unboxed,get_iff.mpr (by kernel_rfl),
    SymbolPrototype.call_ok installed.unboxed _ _ _,installed.instanceof⟩

theorem secondChecks : Checked next := by
  refine ⟨?_,SymbolPrototype.unbox_iff.mp ?_,get_iff.mpr ?_,?_,HasInstance.run_iff.mp ?_⟩
  all_goals kernel_rfl

structure CallsMade : Prop where
  lengthChecks : Checked wrapper
  slotChecks : Checked next
  first : push wrapper (str "length") = some next
  second : push next (str "0") = some complete
  length : Get getter wrapper boxedId lengthKey boxed 2 (.normal (num 1),next)
  hasZero : Search next boxedId (indexKey 0) 2 (some ⟨protoId,getterIndex⟩)
  readZero : Get getter next boxedId (indexKey 0) boxed 2 (.normal (str "en"),complete)
  size : Get reject complete listId lengthKey (.object listId) 1 (.normal (num 2),complete)
  labels : Get reject complete listId (indexKey 0) (.object listId) 1 (.normal (str "length"),complete) ∧
    Get reject complete listId (indexKey 1) (.object listId) 1 (.normal (str "0"),complete)

theorem callsMade : CallsMade := by
  refine ⟨firstChecks,secondChecks,?_,?_,get_iff.mpr ?_,?_,get_iff.mpr ?_,get_iff.mpr ?_,
    get_iff.mpr ?_,get_iff.mpr ?_⟩
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · exact .parent (o:=SymbolPrototype.wrapper) (by kernel_rfl) rfl rfl
      (.own (o:=last) (by kernel_rfl) installed.secondKey)
  all_goals kernel_rfl

end Box
end JsProof.Test262.IntlLocaleLength

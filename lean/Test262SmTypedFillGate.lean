import Test262SmTypedFillIterator
import ObjectTypedRangePrepare

/-!
Model an actual typed getter, detachment and the relative order of capture, conversion call and host action. Allocation and the initial validation cover all admitted lengths, including zero. Keep host-transfer success separate from JS method calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedHook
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

def request (n : Nat) := Request.direct n
def layout (n : Nat) := (request n).layout .int32 .passthrough
def bytesOf (n : Nat) := (request n).capacity .int32
def width (n : Nat) (cap : Capacity) := ((layout n).record cap).length

def Begun (n : Nat) := TypedArraySetup.Built (request n) .int32 .passthrough ∧
  width n (.live (bytesOf n)) = some n

theorem begun {n} (small : n ≤ 4096) : Begun n := by
  have size : (request n).ok .int32 = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true small,rfl⟩
  exact ⟨TypedArraySetup.built (flags:=⟨false,false,false⟩) size (.head _),
    TypedArrays.live_length (TypedArraySetup.in_bounds size .passthrough)⟩

def captured (n : Nat) :=
  let s := (layout n).store (.live (bytesOf n))
  let g := TypedArrayInstances.Getter.buffer
  let h := projection .int32 .prototype g.key
  let k := TypedArrayProperties.propertyKey g.key
  ∀ cb : Calls Unit, Get (TypedArrayInstances.dispatch s cb)
    h (address .prototype .int32) k target 2 (.normal (.object bufferId),h)

theorem buffer (n : Nat) : captured n :=
  TypedArrayStates.inherited_getter (TypedArraySetup.detach (layout n) (bytesOf n)).readBuffer

theorem gone (n : Nat) : width n .detached = none := rfl

def Lookup (n : Nat) (entry : TypedArrayBrands.Entry) (args : List V) :=
  let s := (layout n).store (.live (bytesOf n))
  let h := projection .int32 .prototype (.named entry.key)
  let k := TypedArrayProperties.propertyKey (.named entry.key)
  (∀ cb : Calls Unit, Get cb h (address .prototype .int32) k target 2
    (.normal (.object entry.id),h)) ∧
  TypedArrayBrands.call s (.object entry.id) target args = none

theorem linked {n e} (ready : Begun n) (installed : TypedArrayBrands.resolve .prototype e.key = some e)
    (validation : e.route = .validate) (args : List V) : Lookup n e args := by
  have hit := TypedArrayStates.inherited_method installed (layout n) (.live (bytesOf n)) args
  refine ⟨hit.1,hit.2.trans ?_⟩
  rw [validation,TypedArrayBrands.enter,TypedArrayBrands.checkReceiver]
  have live : TypedArrays.validate ((layout n).store (.live (bytesOf n))).slots
      ((layout n).store (.live (bytesOf n))).load target =
      .normal ((layout n).record (.live (bytesOf n))) := ready.1.validated
  rw [live]

inductive Timing where
  | early | late
  deriving Lean.ToExpr

inductive Mark where
  | read | entered | detach
  deriving DecidableEq, Lean.ToExpr

structure State where
  capacity : Capacity
  trace : List Mark

def holder : Object := ({prototype:=some 0} : Object).put Conversion.valueOfKey (.fresh (.object 2))
def value := Value.object 1
def nodes : List Object := [{},holder,GeneratorMeta.fn 0 "valueOf" 0]
def start (n : Nat) (whenRead : Timing) : Heap State :=
  ⟨nodes,.mk (.live (bytesOf n)) (match whenRead with | .early => [.read] | .late => [])⟩
def last (whenRead : Timing) : Heap State :=
  ⟨nodes,.mk .detached (match whenRead with
    | .early => [.read,.entered,.detach] | .late => [.entered,.read,.detach])⟩

def call (whenRead : Timing) (v : Nat) : Calls State := fun method receiver args h =>
  match method,receiver,args with
  | 2,.object 1,[] =>
    let more := match whenRead with
      | .early => [Mark.entered,.detach]
      | .late => [.entered,.read,.detach]
    (.normal (num v),{h with extra := ⟨.detached,h.extra.trace ++ more⟩})
  | _,_,_ => (.typeError,h)

def conversion (whenRead : Timing) (v : Nat) : Conversion.Operations State :=
  ⟨fun h i k => Objects.get (call whenRead v) h i k (.object i) 2,
   fun _ x => decide (x = .object 2),
   fun h m receiver args => match m with
     | .object i => some (call whenRead v i receiver args h)
     | _ => none⟩

def scalar (whenRead : Timing) (v : Nat) (h : Heap State) (x : V) :
    Option (Objects.Outcome State Datum) := do
  let (.normal (.primitive d),t) ← Conversion.Exotic.run (conversion whenRead v) 0 h
    (some .number) x | none
  pure (← TypedArrayWrite.scalar false d,t)

def numeric {S : Type} (h : Heap S) (x : V) : Option (Objects.Outcome S Number) :=
  match x with
  | .primitive (.number n) => some (.normal n,h)
  | .primitive .undef => some (.normal .nan,h)
  | _ => none

def ops (n : Nat) (whenRead : Timing) (v : Nat) : Ops State :=
  ⟨fun h => width n h.extra.capacity,numeric,scalar whenRead v⟩

structure Detached (n : Nat) (timing : Timing) (v : Nat) : Prop where
  constructed : Begun n
  getter : captured n
  changed : TypedArraySetup.Detached (layout n) (bytesOf n)
  method : Get (call timing v) (start n timing) 1 Conversion.valueOfKey value 2
    (.normal (.object 2),start n timing)
  action : call timing v 2 value [] (start n timing) = (.normal (num v),last timing)
  actual : Conversion.Exotic.FromObject (conversion timing v) 0 (start n timing) 1 (some .number)
    (.normal (num v),last timing)
  converted : (ops n timing v).scalar (start n timing) value = some (.normal (.number (.ofNat v)),last timing)
  bounds : (ops n timing v).check (last timing) = none

theorem detached {n} (small : n ≤ 4096) (timing : Timing) (v : Nat) : Detached n timing v := by
  cases timing <;> exact ⟨begun small,buffer _,TypedArraySetup.detach _ _,
    get_iff.mpr rfl,rfl,Conversion.Exotic.fromObject_iff.mp rfl,rfl,rfl⟩

end JsProof.Test262.SmTypedHook

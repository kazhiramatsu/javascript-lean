import Test262SmTypedFillGate
import Test262TypedSetGateGeometry
import Test262BigIntConversionCast
import ObjectTypedTransferOrder
import ObjectTypedTransferLaws

/-!
An array-like source with an effectful length getter. Distinguish acquiring the target witness, detaching the same backing store and converting the subsequently retrieved property of the source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSet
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



open TryCatch (World)
open TypedArrays
open TypedArrayStates (Layout)
open TypedArrays.Transfer (Context Phase Status)


def config (e : Element) (n : Nat) := (Request.direct n).layout e .passthrough
def bytesOf (e : Element) (n : Nat) := (Request.direct n).capacity e
def live (e : Element) (n : Nat) := Capacity.live (bytesOf e n)

structure Built (e : Element) (n : Nat) : Prop where
  made : TypedArraySetup.Built (.direct n) e .passthrough
  method : TypedSetGate.Lookup (config e n) (live e n)
  slot : ∀ args, TypedArrayBrands.call ((config e n).store (live e n))
    (.object TypedSetGate.method.id) target args = none
  available : ((config e n).record (live e n)).length = some n

theorem built (e : Element) {n} (small : n ≤ 4096) : Built e n := by
  have size : (Request.direct n).ok e = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true small,rfl⟩
  have lookup := TypedSetGate.lookup (config e n) (live e n)
  exact ⟨TypedArraySetup.built (flags:=⟨false,false,false⟩) size (.head _),lookup,
    lookup.2,TypedArrays.live_length (TypedArraySetup.in_bounds size .passthrough)⟩

inductive Mark where
  | length | detached | valueOf

structure State where
  cap : Capacity
  events : List Mark

abbrev Memory := Heap State

def input : Object :=
  (({prototype:=some 0} : Object).put lengthKey (.accessor (some 36) none true true)).put
    (indexKey 0) (.fresh (.object 37))
def holder : Object := ({prototype:=some 0} : Object).put Conversion.valueOfKey (.fresh (.object 38))
def base : World :=
  ((((HarnessSelf.initial.allocate input).2.allocate
     (GeneratorMeta.fn 27 "get length" 0)).2.allocate holder).2.allocate
     (GeneratorMeta.fn 27 "valueOf" 0)).2

theorem ready : Ready base := fun _ _ hit =>
  Heap.allocate_preserves (Heap.allocate_preserves (Heap.allocate_preserves
    (Heap.allocate_preserves hit _) _) _) _

def before (n : Nat) : Memory := ⟨base.nodes,live .bigInt64 n,[]⟩
def after : Memory := ⟨base.nodes,.detached,[.length,.detached]⟩
def converted : Memory := ⟨base.nodes,.detached,[.length,.detached,.valueOf]⟩
def failed : Memory := (converted.allocate SmIntrinsicError.Kind.syntax.object).2

def access (s : Text) : Calls State := fun fn self args h =>
  match fn,self,args with
  | 36,.object 35,[] => (.normal (num 1),
      {h with extra:=⟨.detached,h.extra.events ++ [.length,.detached]⟩})
  | 38,.object 37,[] => (.normal (.primitive (.text s)),
      {h with extra:={h.extra with events:=h.extra.events ++ [.valueOf]}})
  | _,_,_ => (.typeError,h)

def conversion (s : Text) : Conversion.Operations State :=
  ⟨fun h i k => Objects.get (access s) h i k (.object i) h.nodes.length,
   fun _ v => decide (v = .object 38),
   fun h m x args => match m with
     | .object id => some (access s id x args h)
     | _ => none⟩

-- A successful conversion would require the rest of TypedArraySetElement.
-- Keep that unsupported path distinct from an actual SyntaxError.
def put (s : Text) (h : Memory) (dst i : Nat) (arg : V) : Option (Objects.Outcome State Unit) := do
  guard (dst = targetId ∧ i = 0)
  let (.normal primitive,t) ← Conversion.Exotic.run (conversion s) 0 h (some .number) arg | none
  let .syntaxError ← BigIntConversion.toBigInt primitive | none
  let (e,u) := t.allocate SmIntrinsicError.Kind.syntax.object
  pure (.throwValue (.object e),u)

def operations (l : Layout) (s : Text) : Transfer.Ops State where
  has := Transfer.branded (l.store .detached).slots
  info h := Transfer.inspect (l.store h.extra.cap).slots (l.store h.extra.cap).load
  calls := access s
  toNumber := SmTypedHook.numeric
  box h x := match x with | .object j => some (.normal j,h) | _ => none
  put := put s
  copy _ _ _ _ _ := none

theorem stable (l : Layout) (cap : Capacity) : ∀ i, (l.store cap).slots i =
    (l.store .detached).slots i := by
  intro i
  simp only [TypedArrayBrands.Store.slots,Layout.store,
    TypedArrayBrands.Store.push,TypedArrayBrands.Store.node]
  by_cases early : i < TypedArrayBrands.cutoff
  · rw [ite_eq_left early,ite_eq_left early]
  · rw [ite_eq_right early,ite_eq_right early]
    generalize i - TypedArrayBrands.cutoff = j
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | _+25 => rfl

def primary := Transfer.Context.mk target (.object 35) .undef
def machine (n : Nat) (s : Text) := operations (config .bigInt64 n) s

theorem inspected {n} (valid : Built .bigInt64 n) (s : Text) :
    (machine n s).info (before n) targetId = some ⟨n,true⟩ :=
  Transfer.inspect_iff.mpr ⟨(config .bigInt64 n).view,rfl,valid.available,rfl⟩

theorem removed (n : Nat) (s : Text) : (machine n s).info after targetId = none := by rfl

end JsProof.Test262.SmTypedSet

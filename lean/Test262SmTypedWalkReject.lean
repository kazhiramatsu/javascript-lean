import Test262SmTypedWalkTrace
import ObjectArrayDenseTrace
import ObjectProxyDispatch
import Test262Reflexivity
import Test262SmTypedShellTrace

/-!
A dense forEach traverses ten receivers. Its accepted callback predicate requires the exact missing-slot error at each invocation. In particular, a live proxy over an empty typed array has no typed slots of its own and cannot borrow its target's brand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedWalk
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (source Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)

open TypedArrayBrands (call)
open TypedIterCore (method)
open ArrayCallback.Dense (request buffer ops events)

-- Distinct ordinary-slot projections for the Array, ordinary object,
-- RegExp, empty handler and proxy. Only the proxy target is typed.
def first := TypedArrayStates.firstId
def proxyId := first+4
def handlerId := first+3
def candidates : List V :=
  [.undef,.primitive .null,num 1,flag false,.primitive (.text []),.symbol 0,
    .object first,.object (first+1),.object (first+2),.object proxyId]

def store (e : Element) : TypedArrayBrands.Store :=
  let h := (config e 0).store (live e 0)
  let t := ((h.push .plain).push .plain).push .plain
  t.symbol.2

def links (i : ObjectId) : Proxies.Link :=
  if i = proxyId then .live targetId handlerId else .ordinary

def fails (e : Element) (k : Indexed.Kind) (v : V) := decide
  (call (store e) (.object (method k).id) v [] = some (.fail .slot))

theorem all_fail (e : Element) (k : Indexed.Kind) :
    candidates.all (fails e k) = true := by cases k <;> rfl

def callbackSurface : Store :=
  ⟨[{},buffer (some 0) candidates,fn 0 "" 1],()⟩

structure Rejected (c : Ctor) (k : Indexed.Kind) : Prop where
  constructor : Created c (.direct 0)
  live : links proxyId = .live targetId handlerId
  targetSlot : (store c.element).slots targetId = some (config c.element 0).view
  different : proxyId ≠ targetId ∧ proxyId ≠ handlerId ∧ targetId ≠ handlerId
  noForward : (store c.element).slots proxyId = none
  targetEnters : call (store c.element) (.object (method k).id) target [] = none
  all : ∀ v ∈ candidates, call (store c.element) (.object (method k).id) v [] =
    some (.fail .slot)
  loop : ArrayCallback.Executes (ops deny 2 (fails c.element k)) callbackSurface (request 1 2)
    ⟨.normal .undef,callbackSurface,events 1 2 0 candidates⟩

theorem empty_ok : checkInput (.direct 0) = true := by kernel_rfl

set_option maxHeartbeats 1400000 in
theorem rejected (mem : c ∈ roster .any) (k : Indexed.Kind) : Rejected c k := by
  have pass := all_fail c.element k
  refine ⟨created mem (input_iff.mp empty_ok),rfl,rfl,by decide,rfl,?_,?_,?_⟩
  · have dispatch : call (store c.element) (.object (method k).id) target [] =
        TypedArrayBrands.enter (store c.element) target [] .validate := by cases k <;> rfl
    rw [dispatch]
    have size : (TypedArraySetup.Request.direct 0).ok c.element = true := rfl
    have fit := TypedArraySetup.in_bounds size .passthrough
    apply TypedArrayBrands.valid_receiver (w:=SmTypedSeries.view c.element 0)
    exact TypedArrays.accepted_iff.mpr ⟨targetId,(config c.element 0).view,
      SmTypedSet.bytesOf c.element 0,rfl,rfl,rfl,fit,rfl⟩
  · exact fun v h => of_decide_eq_true ((Values.checked_all ..).mp pass v h)
  · exact ArrayCallback.Dense.executes deny 2
      (show callbackSurface.node 1 = some (buffer (some 0) candidates) by rfl) (by decide) pass

end JsProof.Test262.SmTypedWalk

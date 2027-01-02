import FlowClassProxyLayers
import FlowClassOrdinarySet
import FlowClassCopyRelation
import ObjectProxyAssign

/-! Hooks remain independent of the VM. A client can replace any of
the primitive callback plans without changing dispatch, the snapshot
checks, or the program that consumes the internal methods. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyTransfer
open Objects (ObjectId Key Descriptor Heap Object Outcome)
open Objects.Proxies (Link Method Report Hooks)
open Flow (Runs)
open Flow.Linear (effect machine runs_iff effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain)
open Flow.ProxyEffect (dispatch dispatch_iff)
variable {S A B : Type} {ops : Hooks S} {call : Objects.Calls S}

abbrev Code (S A : Type) := Flow.ObjectEffect.Code S Empty Empty A
abbrev V := Objects.Value

structure Port (S : Type) where
  lookup : ObjectId → Method → Code S (Option ObjectId)
  keys : ObjectId → ObjectId → ObjectId → Code S (List Key)
  own : ObjectId → ObjectId → ObjectId → Key → Code S Report
  complete : ObjectId → Code S Descriptor
  read : ObjectId → ObjectId → ObjectId → Key → V → Code S V
  write : ObjectId → ObjectId → ObjectId → Key → V → V → Code S Bool
  fire : Flow.OrdinaryAccess.Dispatcher S Empty Empty

def Feeds (body : Code S A) (fn : Heap S → Outcome S A) :=
  Implements machine body (fun h => some (fn h))

structure Models (m : Port S) (ops : Hooks S) (call : Objects.Calls S) : Prop where
  lookup : ∀ i op, Feeds (m.lookup i op) (fun h => ops.lookup h i op)
  keys : ∀ f i t, Feeds (m.keys f i t) (fun h => ops.keys h f i t)
  own : ∀ f i t k, Feeds (m.own f i t k) (fun h => ops.own h f i t k)
  complete : ∀ i, Feeds (m.complete i) (fun h => ops.complete h i)
  read : ∀ f i t k r, Feeds (m.read f i t k r) (fun h => ops.read h f i t k r)
  write : ∀ f i t k v r, Feeds (m.write f i t k v r) (fun h => ops.write h f i t k v r)
  fire : Flow.OrdinaryAccess.Dispatches machine m.fire call

def respond (fn : Heap S → Outcome S A) : Code S A :=
  .read fun h =>
    let (answer,t) := fn h
    .write t (.done answer)

theorem feeds (fn : Heap S → Outcome S A) : Feeds (respond fn) fn := by
  intro h out t
  rw [runs_iff]
  rfl

def callbacks (ops : Hooks S) (call : Objects.Calls S) : Port S where
  lookup i op := respond fun h => ops.lookup h i op
  keys f i t := respond fun h => ops.keys h f i t
  own f i t k := respond fun h => ops.own h f i t k
  complete i := respond fun h => ops.complete h i
  read f i t k r := respond fun h => ops.read h f i t k r
  write f i t k v r := respond fun h => ops.write h f i t k v r
  fire f r args := respond (call f r args)

theorem implemented (ops : Hooks S) (call : Objects.Calls S) :
    Models (callbacks ops call) ops call where
  lookup _ _ := feeds _
  keys _ _ _ := feeds _
  own _ _ _ _ := feeds _
  complete _ := feeds _
  read _ _ _ _ _ := feeds _
  write _ _ _ _ _ _ := feeds _
  fire _ _ _ := feeds _

end JsProof.JSCert.Registered.ProxyTransfer

import JModelProxyCallReads
import Test262ProxyForwardCheck

/-! The active trap enters once. The total case saves its receiver
or newTarget before reading the two actual argument-array slots. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyActive
open Objects (Heap ObjectId Key Outcome)
open Objects.Assign (indexKey)
open Objects.Proxies.Forward (Arguments listSite)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements fetch)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code named Select Selects Caller)
open ProxyCaller (get get_eq)
open ProxyCommit (Stage stage)
open Test262.ProxyForward (Memory trapId handlerId targetId resultId callId arrayProto links
  otherId outerId setup enabled unpackArgs beginCall selector)
open Test262.GeneratorMeta (num key)
open Test262.CallbackScripts (add)
abbrev Kind := Test262.ProxyForward.Source
abbrev Record := Test262.ProxyForward.State
abbrev Script := Test262.ProxyForward.Program
variable {h u t : Memory} {src : Kind} {i : ObjectId} {v : V} {p : Script}

def returned (v : V) : Code Record V :=
  .read fun h =>
    let (i,t) := h.allocate (Test262.ProxyForward.plain.put (key "sum") (.fresh v))
    .write t (.done (.normal (.object i)))

def finish (build : Bool) (total : V) : Code Record V :=
  if build then returned total else .done (.normal total)

def total (build : Bool) (id : ObjectId) : Code Record V :=
  (get id (indexKey 0)).bind fun a =>
    (get id (indexKey 1)).bind fun b =>
      fetch (add a b) (finish build)

theorem total_eq (build id) (h : Memory) :
    effect (total build id) h = (do
      let a ← Test262.ProxyForward.getThrough h id (indexKey 0)
      let b ← Test262.ProxyForward.getThrough h id (indexKey 1)
      let value ← add a b
      if build then return Test262.ProxyForward.returned h value
      return (.normal value,h)) := by
  rw [total,sequence,get_eq]
  cases Test262.ProxyForward.getThrough h id (indexKey 0) with
  | none => rfl
  | some a =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,get_eq]
    cases Test262.ProxyForward.getThrough h id (indexKey 1) with
    | none => rfl
    | some b =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [Flow.Linear.lookup]
      cases add a b <;> cases build <;> rfl

def enter (h : Memory) := {h with extra.entered := true}

def capture (h : Memory) (count value : V) :=
  {h with extra := {h.extra with count := count, capture := value}}

def body (src : Kind) (value : V) (id : ObjectId) : Code Record V :=
  match src with
  | .saved => .done (.normal (.object resultId))
  | .constant _ _ sum => returned (num sum)
  | .total build .. => .read fun h =>
    fetch (add h.extra.count (num 1)) fun n =>
      .write (capture h n value) (total build id)

def trap (src : Kind) : Caller Record := fun i self args => .read fun h =>
  if i = trapId ∧ self = .object handlerId ∧ h.extra.entered = false then
    fetch (unpackArgs src.build args) fun frame =>
      .write (enter h) (body src frame.1 frame.2)
  else .blocked "unexpected or repeated invocation"

end JsProof.JSCert.Registered.ProxyActive

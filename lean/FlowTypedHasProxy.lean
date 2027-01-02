import FlowTypedHasHooks
import FlowTypedPresenceAttach
import FlowTypedSetSlotsGetter

/-! The prototype trap runs only on the missing ordinary property.
Rechecking the same key after defining the own property keeps the
exact post-throw invocation list. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedHasComposition
open TypedHas
open TypedArrayIndex (Snapshot Classified)
open Objects (Heap Key ObjectId)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory)
open GeneratorMeta (key flag V)
open Flow.Linear (Code effect machine fetch)
open DataViewFlow (Trace)
variable {a : Snapshot} {p : TypedHas.Program} {h t : H}
  {e : Element} {f : Factory}
open Objects.Assign (indexKey)
open TypedArrayIndexComposition (own own_eq)
open Flow.ProxyPresence (connect dispatch)
open TypedSetSlotsComposition (put put_iff)

def ask (a : Snapshot) := inspectKey hooks actions a

structure Proxy (a : Snapshot) : Prop where
  link : Trace (connect TypedHas.link 0 4) start () before
  found : Trace (ask a (indexKey 0)) before (.normal true) before
  absent : Trace (ask a (indexKey 1)) before (.normal false) before
  missing : Trace (own a before foo) () none ()
  lookup : TypedIntrinsic.Read (fun _ _ _ s => (.typeError,s)) before 5 (key "has") 1
    (.normal (.object 6)) before
  trap : Trace (dispatch hooks actions 4 foo) before (.throwValue (.object 8)) after
  raised : Trace (ask a foo) before (.throwValue (.object 8)) after
  fresh : before.node 8 = none ∧ after.node 8 = some {}
  receiver : after.extra = [⟨6,.object 5,args⟩]
  ordinary : Classified foo .ordinary
  define : Trace (put foo {value:=some val}) attached () installedFoo
  final : Trace (ask a foo) finalHeap (.normal true) finalHeap
  trace : finalHeap.extra = after.extra

theorem missing_iff :
    Trace (own a before foo) () none () ↔ TypedArrayIndex.inspect a before foo = some none := by
  rw [Trace,Flow.Linear.Query.trace,own_eq]

theorem proxy_iff : Proxy a ↔ Trapped a := by
  constructor
  · intro ok
    exact ⟨Flow.ProxyPresence.connect_iff.mp (Flow.VM.execution_iff.mp ok.link),
      (inspect_iff models).mp ok.found,(inspect_iff models).mp ok.absent,missing_iff.mp ok.missing,
      TypedIntrinsic.trace_iff.mp ok.lookup,(Flow.ProxyPresence.trace_iff models).mp ok.trap,
      (inspect_iff models).mp ok.raised,ok.fresh,ok.receiver,ok.ordinary,put_iff.mp ok.define,
      (inspect_iff models).mp ok.final,ok.trace⟩
  · intro ok
    exact ⟨Flow.VM.execution_iff.mpr (Flow.ProxyPresence.connect_iff.mpr ok.attachedProxy),
      (inspect_iff models).mpr ok.present,(inspect_iff models).mpr ok.absent,missing_iff.mpr ok.missing,
      TypedIntrinsic.trace_iff.mpr ok.lookup,(Flow.ProxyPresence.trace_iff models).mpr ok.throws,
      (inspect_iff models).mpr ok.through,ok.fresh,ok.receiver,ok.ordinary,put_iff.mpr ok.define,
      (inspect_iff models).mpr ok.final,ok.trace⟩

end JsProof.Test262.TypedHasComposition

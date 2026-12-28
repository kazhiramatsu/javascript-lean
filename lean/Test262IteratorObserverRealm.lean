import Test262IteratorObserverRead

/-!
Specialize temporalHelpers.js observeMethod, formatPropertyName and
propertyBagObserver to their object, method and undefined paths.
The label used by each helper is independent, and only reachable
property keys are accepted. The log is an array in the tested heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorObserver
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take text datum)
open IteratorPlan (staticRead iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root stuck)
open Iteration.From (Handle)
open Assignment.Closing (Hooks returnKey)
open IteratorStream (completed complete_ok)
open IteratorShape (fromId)
open IteratorFrom (ObjectResult initial cfg returnFn func)

open GeneratorMeta (ascii)

theorem proto_key : Iteration.Observed.protoKey = key "getPrototypeOf" := rfl

def property (name : Text) (k : Key) : Option Text := do
  if k = IteratorStream.iteratorKey then return name ++ ascii "[Symbol.iterator]"
  guard (decide (k = Keyed.Constructor.nextKey) || decide (k = returnKey))
  let .string s := k | none
  return if name.isEmpty then s else name ++ [46] ++ s

def event (h : Memory) (log : ObjectId) (op : String) (name : Text) (k : Key) :
    Option Memory := do
  let label ← property name k
  Iteration.Append.push h log [.primitive (.text (ascii op ++ [32] ++ label))]

theorem emitted {h log op name k z} (ok : event h log op name k = some z) :
    ∃ label o n, property name k = some label ∧ h.node log = some o ∧
      Arrays.lengthOf o = some (n,true) ∧
      Iteration.Append.Executes h
        (ArrayEnds.insert log n n [.primitive (.text (ascii op ++ [32] ++ label))]).script z := by
  obtain ⟨label,hit,pushed⟩ := unpack ok
  obtain ⟨o,n,node,size,_,plan⟩ := Iteration.Append.plan pushed
  exact ⟨_,_,_,hit,node,size,plan⟩

def output (o : ObjectResult) : Object :=
  {prototype := some root, properties :=
    [(Keyed.Constructor.valueKey,.fresh (.primitive o.value)),
     (Keyed.Constructor.doneKey,.fresh (flag o.done))]}

structure Context where
  setup : Setup
  log : ObjectId
  expected : Option ObjectId
  target : ObjectId
  original : ObjectId
  replacement : Option ObjectId
  handler : ObjectId
  trap : ObjectId
  proxy : ObjectId

/-- Install a new method by a real property update. The old method
is captured from the base object before any proxy exists. -/
def install (h : Memory) (target original : ObjectId) :
    Option (Option ObjectId × Memory) := do
  guard (decide (staticRead h target returnKey = some (.object original)))
  let (id,t) := h.allocate func
  let (.normal .true,z) ← Objects.set (IteratorFrom.call {}) t target returnKey
    (.object id) (.object target) t.nodes.length | none
  return (some id,z)

theorem installed {h target original id z} (ok : install h target original = some (id,z)) :
    Get (IteratorFrom.call {}) h target returnKey (.object target) h.nodes.length
      (.normal (.object original),h) ∧
    ∃ f t, id = some f ∧ h.allocate func = (f,t) ∧
      Objects.Set (IteratorFrom.call {}) t target returnKey (.object f)
        (.object target) t.nodes.length (.normal true,z) := by
  obtain ⟨_,read,rest⟩ := unpack ok
  obtain ⟨⟨r,t⟩,write,rest⟩ := unpack rest
  cases r with
  | normal b =>
    cases b with
    | true =>
      cases rest
      exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded read)) _,
        _,_,rfl,rfl,Objects.set_iff.mpr write⟩
    | false => cases rest
  | _ => cases rest

def create (h : Memory) (setup : Setup) (late : Bool) : Option (Context × Memory) := do
  let (early,h) := if late then (none,h) else
    let (id,t) := h.allocate IteratorStream.fresh
    (some id,t)
  let (expected,h) := match setup.kind with
    | .identity => let (id,t) := h.allocate (output setup.output); (some id,t)
    | .fresh => (none,h)
  let (original,h) := h.allocate func
  let (target,h) := h.allocate {prototype := some root,properties :=
    [(returnKey,.fresh (.object original))]}
  let (log,h) := match early with
    | some i => (i,h)
    | none => h.allocate IteratorStream.fresh
  let (replacement,h) ← match setup.callName with
    | none => some (none,h)
    | some _ => install h target original
  let (trap,h) := h.allocate func
  let (handler,h) := h.allocate {prototype := some root,properties :=
    [(key "get",.fresh (.object trap))]}
  let (proxy,h) := h.allocate {}
  return (⟨setup,log,expected,target,original,replacement,handler,trap,proxy⟩,h)
end JsProof.Test262.IteratorObserver

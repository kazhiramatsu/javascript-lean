import Test262TypedDefineSyntax
import ObjectIntegrityWalk

/-!
Execute non-index actions on a compact projected heap containing the
visible ordinary descriptors and a dense copy of the index attributes.
The array's byte store is disjoint. Only an explicitly fixed selection
may run preventExtensions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Classified Sample Prepared)
open TypedArraySetup (Request Built tracks factories)
open KeyedTable.Read (take word datum text Reader Atom)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish)
open TypedWindow (Environment)
open DescriptorScripts (Probe)

open Objects.Properties (Field Fields Method Applies)
abbrev Memory := DescriptorScripts.Store

def receiver := Objects.Value.object 1

def attributes (big : Bool) : Attr → List (Field × V)
  | .data => [(.value,fortyTwo false)]
  | .configurable => [(.value,fortyTwo false),(.configurable,flag true)]
  | .linked => [(.value,fortyTwo big),(.writable,flag true),(.configurable,flag true)]
  | .methods | .anonymous => [(.getter,.object 2),(.setter,.object 3),
      (.enumerable,flag false),(.configurable,flag true)]
  | .enumerable => [(.getter,.object 2),(.setter,.object 3),(.enumerable,flag true)]
  | .permanent => [(.getter,.object 2),(.setter,.object 3),
      (.enumerable,flag false),(.configurable,flag false)]
  | .both => [(.getter,.object 2),(.setter,.object 3),
      (.enumerable,flag true),(.configurable,flag false)]

def Attr.object (a : Attr) (big : Bool) : Object :=
  {prototype:=some 0,properties:=(attributes big a).map (fun kv => (kv.1.key,.fresh kv.2))}

def hooks : Objects.Properties.Hooks DescriptorScripts.State :=
  ⟨DescriptorScripts.invoke,fun _ i => decide (i = 2 ∨ i = 3)⟩

def reflected (h : Memory) (k : Key) (a : Attr) (big : Bool) :=
  Objects.Properties.defineProperty .reflect hooks (h.setNode 4 (a.object big)) 2 receiver k (.object 4)

def ordinary (cells : List Datum) : Object :=
  {prototype:=some 0,properties:=Arrays.cells 0 (cells.map (fun d => some (.primitive d)))}

structure Frame where
  heap : Memory
  desc : Option Descriptor := none

def start (k : Family) (s : Style) : Frame :=
  {heap:=⟨[{},ordinary (source k s).cells,{},{},{}],{}⟩}

def EnvValue (k : Key) : V := match k with
  | .string x => .primitive (.text x)
  | .symbol i => .symbol i

structure EnvironmentView where
  style : Style
  family : Family
  dynamic : Key

def EnvironmentView.big (a : EnvironmentView) := decide (a.family = .big)

def step (a : EnvironmentView) (h : Frame) (op : Action) : Option Frame := do
  let keyOf := Name.ref a.dynamic
  let t := h.heap
  let o ← t.node 1
  match op with
  | .functions _ | .symbol _ => return h
  | .put k =>
    let (.normal true,u) ← Objects.set DescriptorScripts.invoke t 1 (keyOf k)
      (flag true) receiver 3 | none
    return {h with heap:=u}
  | .close =>
    guard a.style.onlyFixed
    return {h with heap:=t.setNode 1 (Integrity.close o)}
  | .define k attr ok =>
    let (.normal (.primitive (.flag b)),u) ← reflected t (keyOf k) attr a.big | none
    guard (b = ok)
    return {h with heap:=u}
  | .check k p =>
    let u ← DescriptorScripts.inspectProbe p t receiver (EnvValue (keyOf k)) .undef none
    return {h with heap:=u}
  | .value k =>
    let (.normal value,u) ← Objects.get DescriptorScripts.invoke t 1 (keyOf k) receiver 3 | none
    guard (value = fortyTwo (a.style.loop && a.big))
    return {h with heap:=u}
  | .absent k _ =>
    guard (o.own (keyOf k)).isNone
    return h
  | .descriptor k =>
    let d ← o.own (keyOf k)
    return {h with desc:=some d}
  | .pair =>
    let some (.accessor (some 2) (some 3) _ _) := h.desc | none
    return h
  | .enumerable =>
    guard (h.desc.any Descriptor.enumerable)
    return h
  | .firstMissing =>
    guard (a.style.loop && (o.own (Assign.indexKey 0)).isNone)
    return h
  | .emptyLength =>
    guard a.style.loop
    return h

def run (a : EnvironmentView) : Frame → List Action → Option Frame
  | h,[] => some h
  | h,op::rest => do run a (← step a h op) rest

def accepted (k : Family) (s : Style) (q : Key) :=
  (run ⟨s,k,q⟩ (start k s) s.steps).isSome

theorem converted {h t : Memory} {k : Key} {a : Attr} {big yes : Bool}
    (done : reflected h k a big = some (.normal (flag yes),t)) :
    ∃ d u, Objects.Properties.toDescriptor hooks (h.setNode 4 (a.object big)) 2 (.object 4) =
      some (.normal d,u) ∧ Applies .reflect u 1 k d (.normal (flag yes),t) := by
  obtain ⟨⟨result,u⟩,fields,applied⟩ := Assign.bind_some_iff.mp done
  cases result with
  | normal d => exact ⟨d,u,fields,Objects.Properties.applyOne_iff.mp applied⟩
  | typeError | throwValue => cases applied
end JsProof.Test262.TypedDefine

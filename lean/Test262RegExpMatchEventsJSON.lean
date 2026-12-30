import Test262RegExpMatchEventsEngine

/-! JSON.stringify visits the actual answer. IsArray follows a live
proxy link without calling its get trap. Get of toJSON, length and
elements follows the trap with its original receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpMatchEvents
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpSearchTrace (record Recorded recorded invoke invoked)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)

def brands (s : Site) (x : Start) : Arrays.Brands State where
  array _ i := decide (x.array = some i) || s.bases.contains i
  proxy _ i := link i s.bases

def get (p : Header) (s : Site) (h : World) (i : ObjectId) (k : Key) :=
  Proxies.get (hooks p s) JSONReviver.noGetters h i k (.object i)

def getV (p : Header) (s : Site) (h : World) (v : Objects.Value) (k : Text) :
    Option (Outcome State Objects.Value) := do
  let .object i := v | none
  let (.normal value,t) ← get p s h i (.string k) | none
  if k = JSONWrite.field ∧ value ≠ .undef then none else some (.normal value,t)

theorem get_v (ok : getV p s h (.object i) k = some out) :
    Proxies.get (hooks p s) JSONReviver.noGetters h i (.string k) (.object i) = some out := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  split at b
  next _ _ eq =>
    cases eq
    split at b
    next => cases b
    next => cases b;exact a
  next => cases b

def length (p : Header) (s : Site) (h : World) (i : ObjectId) :
    Option (Outcome State Nat) := do
  let (.normal (.primitive (.number value)),t) ← get p s h i Assign.lengthKey | none
  let n ← Arrays.asLength value
  guard (decide (n ≤ 8))
  return (.normal n,t)

theorem measured (ok : length p s h i = some (.normal n,t)) :
    n ≤ 8 ∧ ∃ value, get p s h i Assign.lengthKey = some (.normal (.primitive (.number value)),t) ∧
    Arrays.asLength value = some n := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  split at b
  next _ _ eq =>
    cases eq
    obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
    obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
    cases f
    exact ⟨of_decide_eq_true (GeneratorMeta.guarded e),_,a,c⟩
  next => cases b

def writer (p : Header) (s : Site) (x : Start) (j : ObjectId) : JSONWrite.Ops State where
  getV := getV p s
  callable _ := false
  call _ _ _ _ := none
  unbox h i := if i = j then some (.normal (.value (.object j)),h) else none
  isArray h i := if i = j then Arrays.isArray (brands s x) h (.object j) else none
  length := length p s
  keys _ _ := none
  number _ := none

def settings (p : Header) (s : Site) (x : Start) (j : ObjectId) : JSONSetup.Ops State where
  writer := writer p s x j
  boxedKey _ _ := none
  boxedSpace _ _ := none

def emit (p : Header) (s : Site) (x : Start) (j : ObjectId)
    (h : World) (expected : Text) : Option World := do
  guard (resolve h (RegExpSymbolCall.encodePath ++ [here p.names.answer j]))
  let (.normal (some answer),t) ← JSONSetup.run (settings p s x j) 2 0 h (.object j)
    .undef .undef | none
  if Harness.same (.text answer) (.text expected) then some t else none

def Emitted (p : Header) (s : Site) (x : Start) (j : ObjectId)
    (h : World) (expected : Text) (t : World) :=
  Resolved h (RegExpSymbolCall.encodePath ++ [here p.names.answer j]) ∧
    ∃ answer, JSONSetup.Run (settings p s x j) 2 0 h (.object j)
      .undef .undef (.normal (some answer),t) ∧
      Harness.same (.text answer) (.text expected) = true

theorem emitted (ok : emit p s x j h expected = some t) : Emitted p s x j h expected t := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  split at d
  next _ _ eq =>
    cases eq
    split at d
    next yes =>
      cases d
      exact ⟨resolved (GeneratorMeta.guarded a),_,JSONSetup.run_iff.mp c,yes⟩
    next => cases d
  next => cases d

end JsProof.Test262.RegExpMatchEvents

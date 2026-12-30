import Test262StringProtocolOverrideRealm

/-! Read and update the captured Script variable. A returned array
is allocated in the updated heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringProtocolOverride
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open Objects.Strings
open RegExpProtocol (Kind)
open StringSplit (slots Dense dense)

def produce (h : World) : Return → Option (Outcome State Objects.Value)
  | .atom x => some (.normal x.value,h)
  | .array xs => do
    let o ← Arrays.literal (some 1) (slots xs)
    let (i,t) := h.allocate o
    return (.normal (.object i),t)

inductive Produced (h : World) : Return → Outcome State Objects.Value → Prop where
  | atom : Produced h (.atom x) (.normal x.value,h)
  | array : Dense o xs → h.allocate o = (i,t) → h.node i = none → t.node i = some o →
      Produced h (.array xs) (.normal (.object i),t)

theorem produced (ok : produce h result = some out) : Produced h result out := by
  cases result with
  | atom x => cases ok;exact .atom
  | array xs =>
    obtain ⟨o,a,b⟩ := Assign.bind_some_iff.mp ok
    cases b
    exact .array (dense a) rfl (h.allocate_fresh o) (h.node_allocate o)

structure Site where
  counter : String
  body : Body
  receiver : ObjectId
  id : ObjectId

def commit (n : String) (h : World) : Option World := do
  guard <| (binding n (number 0)).check h
  GlobalVar.write globalId h (key n) (number 0) (number 1)

structure Committed (n : String) (h t : World) : Prop where
  read : (binding n (number 0)).Read h
  exactCount : RegExpFactory.Incremented 0
  wrote : ∀ strict, GlobalVar.Assigned globalId getter strict h (key n) (number 0) (number 1) t

theorem committed (ok : commit n h = some t) : Committed n h t := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  exact ⟨Lookup.read (GeneratorMeta.guarded a),RegExpFactory.incremented (by decide),
    GlobalVar.assigned getter b⟩

def call (s : Site) (h : World) (f this : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) :=
  if f = .object s.id ∧ this = .object s.receiver ∧ args = s.body.checks.map Atom.value then
    do produce (← commit s.counter h) s.body.result
  else none

structure Called (s : Site) (h : World) (f this : Objects.Value) (args : List Objects.Value)
    (out : Outcome State Objects.Value) : Prop where
  function : f = .object s.id
  receiver : this = .object s.receiver
  arguments : args = s.body.checks.map Atom.value
  result : ∃ t, Committed s.counter h t ∧ Produced t s.body.result out

theorem called (ok : call s h f this args = some out) : Called s h f this args out := by
  unfold call at ok
  split at ok
  next yes =>
    obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
    exact ⟨yes.1,yes.2.1,yes.2.2,_,committed a,produced b⟩
  next => cases ok

end JsProof.Test262.StringProtocolOverride

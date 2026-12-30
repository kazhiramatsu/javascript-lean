import Test262RegExpArrayWatcherRealm

/-! The index is installed with both accessor identities and omitted
attribute bits. The setter has an actual global write if invoked. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpArrayWatcher
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpSymbolCall (binding)
open RegExpTemplate (text Frame library)
open RegExpCursorStore (flagValue number declare declared)
open RegExpStrictReset (Method protocol objectId fetch FoundHook fetched)
open RegExpExecArguments (read Saw saw)

def handlers (p : Setup) : Calls State := fun fn _ args h =>
  if fn = getterId then (.normal (text p.returned),h)
  else if fn = setterId then
    match place h p.names.flag (flagValue p.afterSet) with
    | some t => (.normal .undef,t)
    | none => (.typeError,h)
  else StringScripts.getter fn .undef args h

theorem setter_writes (p : Setup) (v : Objects.Value) (w : Objects.Value)
    (ran : handlers p setterId v [w] h = (.normal .undef,t)) :
    Placed h p.names.flag (flagValue p.afterSet) t := by
  rw [handlers,ite_eq_right (Ne.symm intrinsic.2.2.2),ite_eq_left rfl] at ran
  split at ran
  next seen => cases ran;exact placed seen
  next => cases ran

theorem getter_returns (p : Setup) (v : Objects.Value) (h : World) :
    handlers p getterId v [] h = (.normal (text p.returned),h) := by
  rw [handlers,ite_eq_left rfl]

def callable (p : Setup) : Objects.Properties.Hooks State :=
  ⟨handlers p,fun _ fn => decide (fn = getterId ∨ fn = setterId)⟩

def descriptor : Objects.Descriptor := .accessor (some getterId) (some setterId) false false

def input := proto 0 [(key "get",.fresh (.object getterId)),(key "set",.fresh (.object setterId))]

def paths (p : Setup) := RegExpStrictReset.paths ++ arrayPath ++
  [binding p.names.getter (.object getterId),binding p.names.setter (.object setterId)]

def install (p : Setup) (h : World) : Option World := do
  guard (resolve h (paths p))
  let (i,t) := h.allocate input
  Arrays.installElement (callable p) 3 t 1 p.index i

structure Installed (p : Setup) (h t : World) : Prop where
  names : Resolved h (paths p)
  fresh : h.node (h.allocate input).1 = none
  attributes : (h.allocate input).2.node (h.allocate input).1 = some input
  applied : Arrays.Installs (callable p) 3 (h.allocate input).2 1 p.index (h.allocate input).1 t

theorem installed (ok : install p h = some t) : Installed p h t := by
  obtain ⟨_,pass,applied⟩ := Assign.bind_some_iff.mp ok
  exact ⟨resolved (GeneratorMeta.guarded pass),h.allocate_fresh input,h.node_allocate input,
    Arrays.installed_element applied⟩

end JsProof.Test262.RegExpArrayWatcher

import Test262RegExpMatchEventsCallbacks

/-! The call is restricted to the function just returned by the exec
getter. The result-array reference is captured before postfix increment.
One final null must actually be obtained by the global branch. -/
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
open RegExpSearchTrace (atIndex at_index)

def runExec (p : Header) (s : Site) (h : World) (arg : Objects.Value) :
    Option (Outcome State Objects.Value) := do
  let t ← record h p.names.log p.core.callExec
  guard (resolve t [binding p.names.subject arg,here p.names.results s.results])
  let n ← position t p.names.counter
  let u ← GlobalVar.write globalId t (key p.names.counter) (number n) (number (n+1))
  return (.normal (← atIndex u s.results n),u)

def RanExec (p : Header) (s : Site) (h : World) (arg : Objects.Value)
    (out : Outcome State Objects.Value) :=
  ∃ t u v n, Recorded h p.names.log p.core.callExec t ∧
    Resolved t [binding p.names.subject arg,here p.names.results s.results] ∧
    (binding p.names.counter (number n)).Read t ∧ RegExpFactory.Incremented n ∧
    (∀ strict, GlobalVar.Assigned globalId getter strict t (key p.names.counter)
      (number n) (number (n+1)) u) ∧
    Get getter u s.results (Assign.indexKey n) (.object s.results) 3 (.normal v,u) ∧
    out = (.normal v,u)

theorem ran_exec (ok : runExec p s h arg = some out) : RanExec p s h arg out := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨n,e,f⟩ := Assign.bind_some_iff.mp d
  obtain ⟨_,g,j⟩ := Assign.bind_some_iff.mp f
  obtain ⟨_,k,l⟩ := Assign.bind_some_iff.mp j
  cases l
  obtain ⟨small,read⟩ := positioned e
  have exactAdd := RegExpFactory.incremented (Nat.le_trans (show n+1 ≤ 8 from small)
    (show 8 ≤ 2^53 from by decide))
  exact ⟨_,_,_,_,recorded a,resolved (GeneratorMeta.guarded c),read,exactAdd,
    GlobalVar.assigned getter g,at_index k,rfl⟩

def call (p : Header) (s : Site) (h : World) (f recv : Objects.Value)
    (args : List Objects.Value) : Option (Outcome State Objects.Value) :=
  if f = latest h ∧ recv = .object s.receiver then
    match args with
    | [arg] => runExec p s h arg
    | _ => none
  else none

theorem called (ok : call p s h f recv args = some out) :
    f = latest h ∧ recv = .object s.receiver ∧
    ∃ arg, args = [arg] ∧ RanExec p s h arg out := by
  unfold call at ok
  split at ok
  next yes =>
    split at ok
    next => exact ⟨yes.1,yes.2,_,rfl,ran_exec ok⟩
    next => cases ok
  next => cases ok


def executor (p : Header) (s : Site) : RegExpExec.Ops State where
  strings := { RegExpSteps.ops.strings with
    conversion := ⟨StringScripts.lookup,fun h f => decide (f = latest h),call p s⟩ }
  getter := access p s
  setter := write p s
  fuel := 3
  branded _ _ := false
  builtin _ _ _ := none

def budget := 8
def library (p : Header) (s : Site) : RegExpMatches.Ops State where
  exec := executor p s
  flagsGetter := StringFlags.accessor
  arrayPrototype := 1
  budget _ := budget

def response (p : Header) (s : Site) :=
  RegExpMatchLens.proxies (hooks p s) getter

def path (p : Header) (s : Site) :=
  RegExpProtocol.Kind.matches.loan ++ [here p.names.receiver s.receiver,
    binding p.names.subject (text s.subject)]

end JsProof.Test262.RegExpMatchEvents

import Test262StringProtocolOverrideDispatch

/-! Observe the returned primitive or call join on the actual returned
array. Read the global call counter after the value assertion. -/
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
open StringNormalArgument (method found joinOps)

def compare (c : Compare) (h : World) (v : Objects.Value) : Option World := do
  match c.separator with
  | none =>
    guard (decide (v = c.expected.value))
    return h
  | some sep =>
    let t ← method joinSite h v
    let (.normal s,u) ← ArrayJoin.invoke joinOps t v (text sep) 64 | none
    guard (decide (text s = c.expected.value))
    return u

inductive Compared (c : Compare) (h : World) (v : Objects.Value) : World → Prop where
  | value : c.separator = none → v = c.expected.value → Compared c h v h
  | joined : c.separator = some sep → StringMethodLoan.Resolved joinSite h v t →
      ArrayJoin.Executes joinOps t v (text sep) (.normal s,u) work →
      text s = c.expected.value → Compared c h v u

theorem compared (ok : compare c h v = some u) : Compared c h v u := by
  unfold compare at ok
  split at ok
  next direct =>
    obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
    cases b
    exact .value direct (of_decide_eq_true (GeneratorMeta.guarded a))
  next sep array =>
    obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,d,e⟩ := Assign.bind_some_iff.mp b
    split at e
    next _ _ eq =>
      cases eq
      obtain ⟨_,f,g⟩ := Assign.bind_some_iff.mp e
      cases g
      obtain ⟨_,join,_⟩ := ArrayJoin.invoke_iff.mp d
      exact .joined array (found a) join (of_decide_eq_true (GeneratorMeta.guarded f))
    next => cases e

def observe (n : String) (c : Compare) (h : World) (v : Objects.Value) : Option World := do
  let t ← compare c h v
  guard <| (binding n (number c.count)).check t
  return t

structure Observed (n : String) (c : Compare) (h : World) (v : Objects.Value) (t : World) : Prop where
  result : Compared c h v t
  count : (binding n (number c.count)).Read t

theorem observed (ok : observe n c h v = some t) : Observed n c h v t := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,d,e⟩ := Assign.bind_some_iff.mp b
  cases e
  exact ⟨compared a,Lookup.read (GeneratorMeta.guarded d)⟩

end JsProof.Test262.StringProtocolOverride

import Test262RegExpSplitInheritedMove

/-! The original accessor has no setter. Removing it enables the
assignment that creates an ordinary own data property. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitInherited
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text)
open RegExpTextSeparator (Source make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpActions (Prototype prototype prototype_read)
open RegExpProtocol (Kind)
open RegExpModifier (createRx Entered entered Decoded)
open RegExpItems (objId)
open RegExpGroupView (checkArray ComparedTo compared)
open TopLevel (Env)
open RegExpLexicalMatch (Local localValue local_iff Initialized stored)
open StringMatchIterator (ctor builtinExec)
open RegExpMatchReject (put written)

def reset (h : World) : Option World := do
  if resolve h path && decide (search h 0 slot 3 = some (some ⟨0,accessor⟩)) then
    let (.normal true,u) ← Deletion.remove h 0 slot | none
    if resolve u path then put u 0 slot (text []) else none
  else none

structure Reset (h t : World) : Prop where
  first : Resolved h path
  own : Search h 0 slot 3 (some ⟨0,accessor⟩)
  change : ∃ u, Deletion.Removed h 0 slot (.normal true,u) ∧
    (∀ strict, Deletion.enforce strict (.normal true,u) = (.normal true,u)) ∧
    Resolved u path ∧ Objects.Set StringScripts.getter u 0 slot (text []) (.object 0) 3
      (.normal true,t)

theorem changed (ok : reset h = some t) : Reset h t := by
  unfold reset at ok
  split at ok
  next valid =>
    obtain ⟨names,own⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨_,removed,ok⟩ := Assign.bind_some_iff.mp ok
    split at ok
    next u =>
      split at ok
      next ready =>
        exact ⟨resolved names,search_iff.mpr (of_decide_eq_true own),u,
          Deletion.remove_iff.mp removed,fun _ => rfl,resolved ready,written ok⟩
      next => cases ok
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpSplitInherited

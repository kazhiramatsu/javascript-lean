import Test262RegExpLiveCursor
import Test262RegExpCallbackBridge
import ObjectRegExpContextEntry
import Test262RegExpTemplateCall

/-! Annex B.2.4.1 on an already branded receiver with primitive
arguments. The reset only needs the old brand. For every possible
previous matcher we reconstruct the full internal-slot transition. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpReplaceCompile
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpRecompile (method optional allocate allocated Allocated original scope)
open RegExpCallback (Action install)
open RegExpReplace (parameters functional Rendered Extracted Scanned unboxed)
open RegExpSubstitution (budget Applied applyCall applied_iff)
open RegExpLiveCursor (place Placed placed save Saved saved)
open RegExpProtocol (Kind)
open RegExpClosures (localVar write read_back)
open Objects.RegExpRecompile (Compiled reset reset_write)

structure Edit where
  pattern : Text
  flags : Option Text
  result : Text
  deriving Lean.ToExpr

abbrev Slots := ObjectId → Option Parsed

def edit (i : ObjectId) (e : Edit) (h : World) : Option World := do
  if (method i).check h then
    let o ← h.node i
    let some (.data _ true false false) := o.own lastKey | none
    let some (.valid _) := runtime.classify e.pattern (e.flags.getD []) | none
    return h.setNode i (reset o)
  else none

structure Change (i : ObjectId) (e : Edit) (h t : World) (pre post : Slots) : Prop where
  actual : Compiled runtime ⟨h,pre⟩ (.object i) (text e.pattern) (optional e.flags)
    (.returned i,⟨t,post⟩)
  current : ∃ rule, RegExpRecompile.language.compile e.pattern (e.flags.getD []) = some rule ∧
    post i = some ⟨e.pattern,e.flags.getD [],rule⟩
  frame : ∀ j, j ≠ i → post j = pre j

structure Edited (i : ObjectId) (e : Edit) (h t : World) : Prop where
  lookup : (method i).Read h
  reset : ∃ o v, h.node i = some o ∧ o.own lastKey = some (.data v true false false) ∧
    t = h.setNode i (Objects.RegExpRecompile.reset o)
  modify : ∀ (pre : Slots) p, pre i = some p → ∃ post, Change i e h t pre post

theorem edited (ok : edit i e h = some t) : Edited i e h t := by
  unfold edit at ok
  split at ok
  next call =>
    obtain ⟨o,node,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next v own =>
      split at tail
      next code valid =>
        cases tail
        refine ⟨Lookup.read call,⟨o,v,node,own,rfl⟩,?_⟩
        intro pre p slot
        let m : Machine := ⟨h,pre⟩
        let q : Parsed := ⟨e.pattern,e.flags.getD [],code⟩
        let a := m.install i q (h.setNode i (reset o))
        have brand : Objects.RegExpRecompile.require m (.object i) = some i := by
          rw [Objects.RegExpRecompile.require,show m.slots i = some p from slot]; rfl
        have flags : Objects.RegExpRecompile.input runtime m (optional e.flags) =
            some (.normal (e.flags.getD []),m) := by cases e.flags <;> rfl
        refine ⟨a.slots,?_,⟨code,RegExpRecompile.valid valid,
          Objects.RegExpRecompile.here _ _ _ _⟩,
          fun _ ne => Objects.RegExpRecompile.other _ _ _ ne⟩
        exact .branded brand (.convert rfl (.normal rfl (.normal flags
          (.valid valid ⟨_,_,reset_write runtime.call node own,rfl⟩))))
      next => cases tail
    next => cases tail
  next => cases ok

end JsProof.Test262.RegExpReplaceCompile

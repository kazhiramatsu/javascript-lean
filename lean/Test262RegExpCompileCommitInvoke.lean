import Test262RegExpRecompileRead
import ObjectRegExpCompileCommit

/-! A text pattern with optional flags. Require the live binding,
inherited compile, TypeError, existing brand and own locked cursor.
A successful parse gives the exact replacement slots. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpCompileCommit
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpFlags (Flag)
open RegExpRecompile (Machine Parsed runtime)
open Objects.RegExpRecompile (Compiled)
open RegExpRecompile (Expect optional method Invoked)
open Objects.RegExpRecompile (input text_before_reset failed_commit)

def changePattern (name : String) (i : ObjectId) (s : Text) (f : Option Text)
    (m : Machine) : Option Machine := do
  if resolve m.heap Expect.typeError.path && (RegExpBirth.lookup name i).check m.heap &&
      (method i).check m.heap then
    let _ ← m.slots i
    let o ← m.heap.node i
    let some (.data _ false false false) := o.own lastKey | none
    let some (.valid code) := runtime.classify s (f.getD []) | none
    return m.install i ⟨s,f.getD [],code⟩ m.heap
  else none

structure Changed (name : String) (i : ObjectId) (s : Text) (f : Option Text)
    (m t : Machine) : Prop where
  call : Invoked m name i (.text s) f .typeError t
  prior : ∃ old o v, m.slots i = some old ∧ m.heap.node i = some o ∧
    o.own lastKey = some (.data v false false false)
  new : ∃ code, RegExpRecompile.language.compile s (f.getD []) = some code ∧
    t.slots i = some ⟨s,f.getD [],code⟩
  ordinary : t.heap = m.heap
  rest : ∀ j, j ≠ i → t.slots j = m.slots j

theorem changed (ok : changePattern name i s f m = some t) : Changed name i s f m t := by
  unfold changePattern at ok
  split at ok
  next yes =>
    obtain ⟨path,meth⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨err,lhs⟩ := Bool.and_eq_true_iff.mp path
    obtain ⟨old,slot,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨o,node,remain⟩ := Assign.bind_some_iff.mp rest
    split at remain
    next v lock =>
      split at remain
      next code valid =>
        cases remain
        have f₁ : input runtime m (.primitive (.text s)) = some (.normal s,m) := rfl
        have f₂ : input runtime m (optional f) = some (.normal (f.getD []),m) :=
          by cases f <;> rfl
        have run := text_before_reset slot node lock rfl f₁ f₂ valid
        obtain ⟨_,heap,target,frame⟩ := failed_commit slot node lock rfl f₁ f₂ valid run
        exact ⟨⟨resolved err,Lookup.read lhs,Lookup.read meth,_,_,.text,run⟩,
          ⟨old,o,v,slot,node,lock⟩,⟨code,RegExpRecompile.valid valid,target⟩,heap,frame⟩
      next => cases remain
    next => cases remain
  next => cases ok

end JsProof.Test262.RegExpCompileCommit

import Test262StringSplitSequenceState

/-! Each argument owns a method on a new ordinary object. The method
identity and the receiver identity must match the later conversion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

namespace JsProof.Test262.StringSplitSequence
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Reader Tokens)
open PrimitiveHome (key)
open StringScripts (World State getter proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open Strings.Composition (text)
open RegExpIterator (globalId functionPrototype)
open RegExpTextSeparator (initial Source methodId)
open Conversion (Hint)

def create (hint : Hint) (h : World) : Site × World :=
  let (i,u) := h.allocate (proto 0)
  let (f,t) := u.allocate (proto functionPrototype)
  (⟨i,f⟩,t.setNode i ((proto 0).put hint.first (.fresh (.object f))))

def install (h : World) (hint : Hint) (name : String) : Option (Site × World) := do
  let (site,t) := create hint h
  return (site,← GlobalVar.place globalId t (key name) (.object site.owner))

def Installed (h : World) (hint : Hint) (name : String) (site : Site) (u : World) :=
  ∃ a b t, h.allocate (proto 0) = (site.owner,a) ∧ h.node site.owner = none ∧
    a.allocate (proto functionPrototype) = (site.fn,b) ∧ a.node site.fn = none ∧
    b.node site.owner = some (proto 0) ∧
    t = b.setNode site.owner ((proto 0).put hint.first (.fresh (.object site.fn))) ∧
    ∀ strict, GlobalVar.Placed globalId getter strict t (key name) (.object site.owner) u

theorem installed (ok : install h hint name = some (x,u)) :
    Installed h hint name x u := by
  unfold install at ok
  obtain ⟨_,placed,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨_,_,_,rfl,h.allocate_fresh (proto 0),rfl,(h.allocate (proto 0)).2.allocate_fresh (proto functionPrototype),
    Heap.allocate_preserves (h.node_allocate (proto 0)) (proto functionPrototype),rfl,GlobalVar.placed _ placed⟩

def Head.refs (p : Head) (s : Sites) : List Lookup :=
  [⟨globalId,key p.separator,.object s.delimiter.owner⟩,⟨globalId,key p.cap,.object s.bound.owner⟩]

def inputs (p : Head) : Option (Sites × World) := do
  let h ← openLog p
  let (a,t) ← install h .string p.separator
  let (b,u) ← install t .number p.cap
  let w ← RegExpTextSeparator.lookup u (text p.subject)
  let s := Sites.mk a b
  guard (decide (a.fn ≠ b.fn) && resolve w (p.refs s))
  return (s,w)

structure Inputs (p : Head) (s : Sites) (w : World) : Prop where
  built : ∃ h t u, Begun p h ∧ Installed h .string p.separator s.delimiter t ∧
    Installed t .number p.cap s.bound u ∧
    StringSplit.Lookup u StringSplit.splitKey (.object methodId) (text p.subject) w
  separate : s.delimiter.fn ≠ s.bound.fn
  refs : Resolved w (p.refs s)

theorem prepared (ok : inputs p = some (s,w)) : Inputs p s w := by
  obtain ⟨h,a,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,t⟩,b,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨y,u⟩,c,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,d,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,good,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  obtain ⟨ne,seen⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded good)
  exact ⟨⟨h,t,u,begun a,installed b,installed c,RegExpTextSeparator.looked d⟩,
    of_decide_eq_true ne,resolved seen⟩

end JsProof.Test262.StringSplitSequence

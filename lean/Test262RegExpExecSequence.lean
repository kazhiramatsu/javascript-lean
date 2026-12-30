import Test262RegExpExecValues
import Test262RegExpTemplateStep

/-! Shared for-of proof. Allocate and populate the source before
acquiring the iterator. Each body runs on the actual value returned by
the corresponding step. Its heap feeds the very next iterator step. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpExecFallback
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpTemplate (text Frame Created create created library)
open RegExpCallableResult (initial iteratorPath matchPath)
open RegExpExec (execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open Iteration
open RegExpTemplate (method following)
open RegExpDot (owner layout)

def beginLoop (xs : List Atom) (h : World) : Option (List Objects.Value × Indexed.World State) := do
  let (i,u) := h.allocate empty
  let (values,t) ← fill i xs 0 u
  if (method i).check t then
    let (j,w) := t.allocate (proto owner)
    if (following j).check w then return (values,Indexed.start w i .value)
  none

def Began (xs : List Atom) (h : World) (vs : List Objects.Value) (w : Indexed.World State) :=
  ∃ i u t j z, h.allocate empty = (i,u) ∧ h.node i = none ∧ Filled i xs 0 u vs t ∧
    (method i).Read t ∧ t.allocate (proto owner) = (j,z) ∧ t.node j = none ∧
    (following j).Read z ∧ w = Indexed.start z i .value

theorem began (ok : beginLoop xs h = some (vs,w)) : Began xs h vs w := by
  obtain ⟨⟨vals,t⟩,built,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next left =>
    split at rest
    next right =>
      cases rest
      exact ⟨_,_,_,_,_,rfl,h.allocate_fresh empty,filled built,Lookup.read left,rfl,
        t.allocate_fresh (proto owner),Lookup.read right,rfl⟩
    next => cases rest
  next => cases rest

abbrev Relation := Objects.Value → World → World → Prop

inductive Iterated (P : Relation) :
    List Objects.Value → Indexed.World State → Indexed.World State → Prop where
  | done : Indexed.Step (Indexed.plain layout) w (j,t) →
      ArrayBody.finished t j → Iterated P [] w t
  | next : Indexed.Step (Indexed.plain layout) w (j,t) → ArrayBody.active t j x →
      P x t.heap h → Iterated P xs {t with heap := h} z → Iterated P (x :: xs) w z

theorem iterated {f : ArrayBody.Action State} {P : Relation}
    (link : ∀ {x h t}, f x h = some t → P x h t)
    (ok : ArrayBody.Walk layout f xs w t) : Iterated P xs w t := by
  induction ok with
  | done called stop => exact .done called stop
  | next called active performed _ ih => exact .next called active (link performed) ih

def loop (xs : List Atom) (body : ArrayBody.Action State) (h : World) : Option World := do
  let (vs,w) ← beginLoop xs h
  let t ← ArrayBody.drain layout body vs w
  return t.heap

def Looped (xs : List Atom) (P : Relation) (h t : World) :=
  ∃ vs w z, Began xs h vs w ∧ vs.length = xs.length ∧ Iterated P vs w z ∧
    z.cursor.source = none ∧ t = z.heap

theorem looped {body : ArrayBody.Action State} {P : Relation}
    (link : ∀ {x h t}, body x h = some t → P x h t) (ok : loop xs body h = some t) :
    Looped xs P h t := by
  obtain ⟨⟨vs,w⟩,start,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨z,walk,done⟩ := Assign.bind_some_iff.mp more
  cases done
  have ready := began start
  obtain ⟨_,_,_,_,_,_,_,made,_⟩ := ready
  have steps := ArrayBody.drained walk
  exact ⟨vs,w,z,began start,made.length,iterated link steps,steps.exhausted,rfl⟩

end JsProof.Test262.RegExpExecFallback

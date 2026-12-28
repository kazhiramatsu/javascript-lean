import Test262RegExpTemplateFactory
import Test262RegExpTemplateCall

/-! A dense literal of flags drives a real synchronous array iterator.
Keep the world produced by each complete constructor and callback
body alive through the final iteration. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTemplate
open Objects
open Objects.Iteration
open Values (Text)
open StringScripts (State World proto)
open IteratorObjects (nextKey iteratorKey)
open RegExpMatch (Lookup)
open RegExpDot (layout owner valuesId nextId)

def values (fs : List Text) := fs.map text
def dense (fs : List Text) := Arrays.literal (some 1) ((values fs).map some)
def method (id : ObjectId) : Lookup := ⟨id,iteratorKey,.object valuesId⟩
def following (id : ObjectId) : Lookup := ⟨id,nextKey,.object nextId⟩

def beginLoop (fs : List Text) (h : World) : Option (Indexed.World State) := do
  let o ← dense fs
  let (i,t) := h.allocate o
  if (method i).check t then
    let (j,u) := t.allocate (proto owner)
    if (following j).check u then return Indexed.start u i .value
  none

def Began (fs : List Text) (h : World) (w : Indexed.World State) :=
  ∃ o i t j u, dense fs = some o ∧ h.allocate o = (i,t) ∧ h.node i = none ∧
    (method i).Read t ∧ t.allocate (proto owner) = (j,u) ∧ t.node j = none ∧
    (following j).Read u ∧ w = Indexed.start u i .value

theorem began (ok : beginLoop fs h = some w) : Began fs h w := by
  obtain ⟨o,hit,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next first =>
    split at rest
    next second =>
      cases rest
      exact ⟨o,_,_,_,_,hit,rfl,h.allocate_fresh o,Lookup.read first,rfl,
        (h.allocate o).2.allocate_fresh (proto owner),Lookup.read second,rfl⟩
    next => cases rest
  next => cases rest

abbrev Body := Frame → World → Option World

def action (s : Text) (body : Body) : ArrayBody.Action State
  | .primitive (.text f),h => do
    let (x,t) ← create false s f h
    body x t
  | _,_ => none

inductive Iterated (s : Text) (P : Frame → World → World → Prop) :
    List Text → Indexed.World State → Indexed.World State → Prop where
  | done : Indexed.Step (Indexed.plain layout) w (j,t) →
      ArrayBody.finished t j → Iterated s P [] w t
  | next : Indexed.Step (Indexed.plain layout) w (j,t) →
      ArrayBody.active t j (text f) → Created false s f t.heap x u → P x u h →
      Iterated s P fs {t with heap := h} z → Iterated s P (f :: fs) w z

theorem iterated {P : Frame → World → World → Prop} {body : Body}
    (run : ∀ {x h t}, body x h = some t → P x h t)
    (ok : ArrayBody.Walk layout (action s body) (values fs) w z) :
    Iterated s P fs w z := by
  induction fs generalizing w with
  | nil =>
    cases ok with
    | done step last => exact .done step last
  | cons f fs ih =>
    cases ok with
    | next step read call rest =>
      obtain ⟨⟨x,t⟩,fresh,last⟩ := Assign.bind_some_iff.mp call
      exact .next step read (created fresh) (run last) (ih rest)

def loop (s : Text) (fs : List Text) (body : Body) (h : World) := do
  let w ← beginLoop fs h
  let z ← ArrayBody.drain layout (action s body) (values fs) w
  return z.heap

def Looped (s : Text) (fs : List Text) (P : Frame → World → World → Prop) (h t : World) :=
  ∃ w z, Began fs h w ∧ Iterated s P fs w z ∧ z.cursor.source = none ∧ z.heap = t

theorem looped {P : Frame → World → World → Prop} {body : Body}
    (run : ∀ {x h t}, body x h = some t → P x h t)
    (ok : loop s fs body h = some t) : Looped s fs P h t := by
  obtain ⟨w,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨z,went,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  have walk := ArrayBody.drained went
  exact ⟨w,z,began first,iterated run walk,walk.exhausted,rfl⟩

end JsProof.Test262.RegExpTemplate


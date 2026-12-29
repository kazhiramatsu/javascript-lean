import Test262UsingShadowCells
import Test262UsingConstantRun
import Test262UsingLoopClassic

/-!
Instantiate i before the lexical declarations, but defer its initializer until the outer x and y have acquired their resources. The four RHS objects are constructed in declaration order. Their const names are projected as separate immutable slots, not properties of the global object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingShadow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)


open UsingConstant (fresh Fresh made)
open UsingRun (Ticket)
open UsingOrder (hint)

def distinct (ids : Slots ObjectId) : Prop :=
  ids.outerX ≠ ids.outerY ∧ ids.outerX ≠ ids.innerX ∧ ids.outerX ≠ ids.innerY ∧
    ids.outerY ≠ ids.innerX ∧ ids.outerY ≠ ids.innerY ∧ ids.innerX ≠ ids.innerY

instance (ids) : Decidable (distinct ids) := by unfold distinct; infer_instance

def start (a : Bool) :=
  let h := ResourceEffect.realm (hint a)
  if a then (ResourcePromise.fresh 11 h).2.allocate {}
  else (2,h)

def setup (a : Bool) : Option (Slots ObjectId × Frame) := do
  let (i,h) := start a
  let u ← GlobalVar.introduce i h (key "i")
  let env : Env := {family:=hint a,scope:=i}
  let (ox,f) ← fresh ⟨env,u⟩
  let (oy,g) ← fresh f
  let (ix,t) ← fresh g
  let (iy,v) ← fresh t
  let ids := Slots.mk ox oy ix iy
  guard (distinct ids)
  return (ids,v)

def Created (a : Bool) (ids : Slots ObjectId) (v : Frame) : Prop :=
  let i := (start a).1
  let h := (start a).2
  let env : Env := {family:=hint a,scope:=i}
  ∃ u f g t,
    (∀ strict, GlobalVar.Introduced i strict h (key "i") u) ∧
    Fresh ⟨env,u⟩ ids.outerX f ∧ Fresh f ids.outerY g ∧ Fresh g ids.innerX t ∧
    Fresh t ids.innerY v ∧ distinct ids

theorem created {a ids v} (ok : setup a = some (ids,v)) : Created a ids v := by
  obtain ⟨u,initial,rest⟩ := unpack ok
  obtain ⟨⟨ox,f⟩,x,rest⟩ := unpack rest
  obtain ⟨⟨oy,g⟩,y,rest⟩ := unpack rest
  obtain ⟨⟨ix,t⟩,i,rest⟩ := unpack rest
  obtain ⟨⟨iy,w⟩,j,rest⟩ := unpack rest
  obtain ⟨_,diff,last⟩ := unpack rest
  cases last
  exact ⟨u,f,g,t,GlobalVar.introduced initial,made x,made y,made i,made j,gate.mp diff⟩

def acquire (a : Bool) (f : Frame) (i : ObjectId) : Option (Ticket × Frame) := do
  guard (f.env.family = hint a)
  let (item,h) ← UsingRun.capture (ResourceEffect.hooks f.env) (hint a) i f.heap
  guard (item.wrapped = a)
  return (item,{f with heap:=h})

def Acquired (a : Bool) (f : Frame) (i : ObjectId) (item : Ticket) (t : Frame) : Prop :=
  f.env.family = hint a ∧ item.receiver = i ∧ item.wrapped = a ∧ t.env = f.env ∧
    UsingRun.Captured (ResourceEffect.hooks f.env) (hint a) i f.heap item t.heap

theorem acquired {a f i item t} (ok : acquire a f i = some (item,t)) : Acquired a f i item t := by
  obtain ⟨_,k,rest⟩ := unpack ok
  obtain ⟨⟨x,h⟩,got,rest⟩ := unpack rest
  obtain ⟨_,wrapped,last⟩ := unpack rest
  cases last
  have chosen := UsingRun.captured got
  exact ⟨gate.mp k,chosen.selection.1,gate.mp wrapped,rfl,chosen⟩

end JsProof.Test262.UsingShadow

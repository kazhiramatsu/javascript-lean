import Test262UsingShadowSetup

/-!
Execute the single loop iteration with an independent disposal boundary at the end of the body and of the for head. The body disposer therefore runs before the counter increment. The two outer registrations remain live across that loop.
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


open UsingRun (Ticket)
open UsingOrder (hint)
open UsingLoop (test tested Tested Counted)

def enter (a : Bool) (ids : Slots ObjectId) (f : Frame) : Option (Slots Ticket × Frame) := do
  let (x,u) ← acquire a f ids.outerX
  let (y,v) ← acquire a u ids.outerY
  let h ← GlobalVar.place v.env.scope v.heap (key "i") (num 0)
  let (i,w) ← acquire a {v with heap:=h} ids.innerX
  guard (test w = some true)
  let (j,z) ← acquire a w ids.innerY
  return (⟨x,y,i,j⟩,z)

structure Entered (a : Bool) (ids : Slots ObjectId) (f : Frame) (items : Slots Ticket) (z : Frame) : Prop where
  bindings : Scopes ids
  trace : ∃ u v h w, Acquired a f ids.outerX items.outerX u ∧
    Acquired a u ids.outerY items.outerY v ∧
    (∀ strict, GlobalVar.Placed v.env.scope (ResourceStack.calls v.env.family) strict
      v.heap (key "i") (num 0) h) ∧
    Acquired a {v with heap:=h} ids.innerX items.innerX w ∧ Tested w true ∧
    Acquired a w ids.innerY items.innerY z

theorem entered {a ids f items z} (ok : enter a ids f = some (items,z)) :
    Entered a ids f items z := by
  obtain ⟨⟨x,u⟩,xo,rest⟩ := unpack ok
  obtain ⟨⟨y,v⟩,yo,rest⟩ := unpack rest
  obtain ⟨h,place,rest⟩ := unpack rest
  obtain ⟨⟨i,w⟩,xi,rest⟩ := unpack rest
  obtain ⟨_,yes,rest⟩ := unpack rest
  obtain ⟨⟨j,t⟩,yi,last⟩ := unpack rest
  cases last
  exact ⟨scopes ids,u,v,h,w,acquired xo,acquired yo,GlobalVar.placed _ place,
    acquired xi,tested (gate.mp yes),acquired yi⟩

def release (a : Bool) (items : List Ticket) (f : Frame) : Option Frame := do
  let (.ok .undef,h) ← UsingRun.dispose f.env (hint a) items (.ok .undef) f.heap | none
  return {f with heap:=h}

def Released (a : Bool) (items : List Ticket) (f u : Frame) :=
  u.env = f.env ∧ UsingRun.Disposed f.env (hint a) items (.ok .undef) f.heap
    (items.map Ticket.call) (.ok .undef,u.heap)

theorem released {a items f t} (ok : release a items f = some t) : Released a items f t := by
  obtain ⟨⟨result,h⟩,executed,last⟩ := unpack ok
  cases result with
  | error => cases last
  | ok v =>
    cases v with
    | primitive d =>
      cases d <;> cases last
      exact ⟨rfl,UsingRun.disposed executed⟩
    | _ => cases last

def checkPair (x y : Ticket) (a b : ObjectId) :=
  decide (x.receiver = a) && decide (y.receiver = b)

def leave (a : Bool) (expect : Slots ObjectId) (items : Slots Ticket) (f : Frame) :
    Option Frame := do
  guard (checkPair items.innerX items.innerY expect.innerX expect.innerY)
  let u ← release a [items.innerY] f
  let h ← ResourceEffect.increment u.env u.heap u.env.scope "i"
  let v := {u with heap:=h}
  guard (test v = some false)
  let w ← release a [items.innerX] v
  guard (checkPair items.outerX items.outerY expect.outerX expect.outerY)
  release a [items.outerY,items.outerX] w

def Checked (x y : Ticket) (a b : ObjectId) : Prop := x.receiver = a ∧ y.receiver = b

theorem checked {x y a b} (ok : checkPair x y a b = true) : Checked x y a b := by
  rw [checkPair,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  exact ok

def Left (a : Bool) (expect : Slots ObjectId) (items : Slots Ticket) (f out : Frame) : Prop :=
  ∃ u h w, Checked items.innerX items.innerY expect.innerX expect.innerY ∧
    Released a [items.innerY] f u ∧ Counted u h ∧ Tested {u with heap:=h} false ∧
    Released a [items.innerX] {u with heap:=h} w ∧
    Checked items.outerX items.outerY expect.outerX expect.outerY ∧
    Released a [items.outerY,items.outerX] w out

theorem left {a expect items f out} (ok : leave a expect items f = some out) :
    Left a expect items f out := by
  obtain ⟨_,inner,rest⟩ := unpack ok
  obtain ⟨u,body,rest⟩ := unpack rest
  obtain ⟨h,inc,rest⟩ := unpack rest
  obtain ⟨_,no,rest⟩ := unpack rest
  obtain ⟨w,head,rest⟩ := unpack rest
  obtain ⟨_,outer,last⟩ := unpack rest
  exact ⟨u,h,w,checked (guarded inner),released body, ResourceEffect.counted inc,
    tested (gate.mp no),released head,checked (guarded outer),released last⟩

end JsProof.Test262.UsingShadow

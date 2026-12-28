import Test262RegExpReplacementSearch

/-! Coercing the replacement precedes testing for an unmatched
literal search. The captured toString method is bound before the
ordinary write that shadows it. A fresh second regexp has no such
override and its displayed string becomes a replacement template. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpReplacementRendering
open Objects
open RegExpDisplay (Render)
open RegExpRecompile (Machine displayId)
open RegExpMatch (Resolved resolve resolved)
open StringScripts (getter)
open RegExpTemplate (text)
open Values (Text)
open Objects.Strings.Replacement (positions)

def bindPath (i : ObjectId) := RegExpRecompile.display i :: binding

def overrideMethod (m : Machine) (i : ObjectId) : Option (Override × Machine) := do
  if resolve m.heap (bindPath i) then
    let (j,h) := m.heap.allocate (named "bound toString")
    let (k,t) := h.allocate (named "")
    let (.normal true,u) ← Objects.set getter t i Conversion.toStringKey (.object k) (.object i) 3 | none
    return (⟨k,j,displayId,.object i,[]⟩,{m with heap := u})
  else none

structure Overridden (m : Machine) (i : ObjectId) (o : Override) (t : Machine) : Prop where
  target : Resolved m.heap (bindPath i)
  capture : o.old = ⟨displayId,.object i,[]⟩
  installed : ∃ h u, m.heap.allocate (named "bound toString") = (o.bound,h) ∧
    m.heap.node o.bound = none ∧ h.allocate (named "") = (o.arrow,u) ∧ h.node o.arrow = none ∧
    Objects.Set getter u i Conversion.toStringKey (.object o.arrow) (.object i) 3 (.normal true,t.heap)
  intact : t.slots = m.slots

theorem overridden (ok : overrideMethod m i = some (o,t)) : Overridden m i o t := by
  unfold overrideMethod at ok
  split at ok
  next path =>
    dsimp only at ok
    obtain ⟨_,ran,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next =>
      cases tail
      exact ⟨resolved path,rfl,⟨_,_,rfl,m.heap.allocate_fresh (named "bound toString"),rfl,
        (m.heap.allocate (named "bound toString")).2.allocate_fresh (named ""),set_iff.mpr ran⟩,rfl⟩
    next => cases tail
  next => cases ok

structure Job where
  first : RegExpSetSite.Literal
  subject : Text
  needle : Text
  unchanged : Text
  count : Nat
  nextSubject : Text
  nextNeedle : Text
  second : RegExpSetSite.Literal
  expected : Text
  deriving Lean.ToExpr

def value (render : Render) (m : Machine) (o : Override) (i : ObjectId) (p : Job) :
    Option Text := do
  let (s,t) ← invoke render m (some o) i false p.subject (text p.needle) (.object i)
  if s = p.unchanged ∧ t.heap.extra.ticks.length = p.count then
    let (j,u) ← create t p.second
    let (answer,_) ← invoke render u none j false p.nextSubject (text p.nextNeedle) (.object j)
    return answer
  else none

def ValuePath (render : Render) (m : Machine) (o : Override) (i : ObjectId) (p : Job) (answer : Text) :=
  ∃ t j u w, Called render m (some o) i false p.subject (text p.needle) (.object i) p.unchanged t ∧
    t.heap.extra.ticks.length = p.count ∧ Created t p.second j u ∧
    Called render u none j false p.nextSubject (text p.nextNeedle) (.object j) answer w

theorem evaluated (ok : value render m o i p = some answer) : ValuePath render m o i p answer := by
  obtain ⟨⟨_,_⟩,ran,more⟩ := Assign.bind_some_iff.mp ok
  dsimp only at more
  split at more
  next good =>
    obtain ⟨same,count⟩ := good
    cases same
    obtain ⟨⟨_,_⟩,fresh,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨⟨_,_⟩,hit,last⟩ := Assign.bind_some_iff.mp more
    cases last
    exact ⟨_,_,_,_,called ran,count,created fresh,called hit⟩
  next => cases more

def shape (p : Job) :=
  positions .once p.subject p.needle = [] ∧ p.subject = p.unchanged ∧
    p.count = 1 ∧ positions .once p.nextSubject p.nextNeedle = [0]

instance (p : Job) : Decidable (shape p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def distinguish (p : Job) : Option Text := do
  if shape p then
    let (i,t) ← create initial p.first
    let (o,u) ← overrideMethod t i
    let a ← value compact u o i p
    let b ← value grouped u o i p
    if a = p.expected ∧ b ≠ p.expected then return b
  none

def Distinguished (p : Job) (other : Text) :=
  shape p ∧ ∃ i t o u, Created initial p.first i t ∧ Overridden t i o u ∧
    ValuePath compact u o i p p.expected ∧ ValuePath grouped u o i p other ∧ other ≠ p.expected

theorem distinguished (ok : distinguish p = some other) : Distinguished p other := by
  unfold distinguish at ok
  split at ok
  next good =>
    obtain ⟨⟨_,_⟩,fresh,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,changed,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,direct,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,alternate,tail⟩ := Assign.bind_some_iff.mp more
    split at tail
    next both =>
      obtain ⟨eq,ne⟩ := both
      cases eq
      cases tail
      exact ⟨good,_,_,_,_,created fresh,overridden changed,evaluated direct,evaluated alternate,ne⟩
    next => cases tail
  next => cases ok

end JsProof.Test262.RegExpReplacementRendering

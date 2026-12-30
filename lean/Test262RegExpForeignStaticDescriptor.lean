import Test262RegExpPrototypeForeignGetter

/-! Both descriptors are obtained with the home
Object.getOwnPropertyDescriptor. Each error instead belongs to the
realm of the actual getter. The constructor identity, rather than an
error name, is read through the newly allocated exception. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpForeignStatic
open Objects
open RegExpPrototypeForeign
open StringScripts (World State)
open PrimitiveHome (key)
open IntrinsicOwn (Reads)
open Values (Text)

def srcKey := RegExpConstructor.sourceKey

structure Acquired (s : World) (owner : Side) (t : World) : Prop where
  result : ∃ i, IntrinsicOwn.getOwnDescriptor s owner.proto (Side.home.atId 0) srcKey =
    some (.normal (.object i),t) ∧
    IntrinsicOwn.Fresh s t (Side.home.atId 0) i
      (RegExpDisplay.descriptor (owner.atId 8)) ∧
    Reads t i (key "get") (.object (owner.atId 8))
  retained : Rooted t

theorem acquired {s} (r : Side) (root : Rooted s) : ∃ t, Acquired s r t := by
  obtain ⟨j,t,event,fresh⟩ := IntrinsicOwn.returned
    (root (prototype r).1) (role r .source).1 (Side.home.atId 0)
  exact ⟨t,⟨j,event,fresh,fresh.read (f := .getter) rfl⟩,
    fun hit => fresh.preserves (root hit)⟩

def exception (r : Side) : Object := ⟨some (r.atId 6),true,[]⟩

structure Raised (h : World) (methodRealm receiver : Side) (t : World) : Prop where
  call : ∀ call : Calls State, Get call h (methodRealm.atId 8) (key "call")
    (.object (methodRealm.atId 8)) 2 (.normal (.object (methodRealm.atId 2)),h)
  render : ∀ showSource, applyGetter showSource methodRealm receiver.rx .source = .typeError
  created : t = (h.allocate (exception methodRealm)).2
  thrown : ∀ call : Calls State,
    Get call t (h.allocate (exception methodRealm)).1 (key "constructor")
      (.object (h.allocate (exception methodRealm)).1) 2
      (.normal (.object (methodRealm.atId 5)),t)
  retained : Rooted t

theorem raised {h : World} (root : Rooted h) (r s : Side) (diff : s.proto ≠ r.proto) :
    ∃ t, Raised h r s t := by
  have fn : start.node (r.atId 1) = some ⟨some (r.atId 0),true,[(key "call",method r 2)]⟩ :=
    by cases r <;> rfl
  have proto : start.node (r.atId 6) =
      some ⟨some (r.atId 21),true,[(key "constructor",method r 5)]⟩ := by cases r <;> rfl
  have stable : Rooted (h.allocate (exception r)).2 := root.extend (exception r)
  refine ⟨_,?_,?_,rfl,?_,stable⟩
  · intro call
    exact ⟨_,.parent (root (role r .source).2.2) rfl rfl
      (.own (root fn) (d := method r 2) rfl),.data⟩
  · intro showSource
    exact RegExpDisplay.other (slots := fun _ => none) rfl diff showSource
  · intro call
    exact ⟨_,.parent (Heap.node_allocate h (exception r)) rfl rfl
      (.own (stable proto) (d := method r 5) rfl),.data⟩

def Exchanged :=
  Published .home ∧ Published .guest ∧ Side.home.atId 5 ≠ Side.guest.atId 5 ∧
  ∃ u v w t, Acquired start .home u ∧ Acquired u .guest v ∧
    Raised v .home .guest w ∧ Raised w .guest .home t

theorem exchanged : Exchanged := by
  obtain ⟨u,a⟩ := acquired .home initial
  obtain ⟨v,b⟩ := acquired .guest a.retained
  have ne := separate 4 4 (by decide)
  obtain ⟨w,x⟩ := raised b.retained .home .guest ne.symm
  obtain ⟨t,y⟩ := raised x.retained .guest .home ne
  exact ⟨published _,published _,separate 5 5 (by decide),u,v,w,t,a,b,x,y⟩

end JsProof.Test262.RegExpForeignStatic

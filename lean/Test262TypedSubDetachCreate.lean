import Test262TypedSubDetachConvert

/-!
Capture constructor arguments after the source is detached. Project
both branded objects into the same heap and validate only the returned
object. A region argument list imposes no minimum output length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSubDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrays.Window (Span Prepared)
open TypedArrays.Species (Arguments number Produced)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Detached)
open TypedSpecies (sourceBuffer outputBuffer resultId customId symbol)
open TypedSpeciesDefault (fresh fresh_length)

def choice : SpeciesConstructor.Ops State :=
  ⟨2,2,inert,4,fun _ i => decide (i = 2 ∨ i = customId)⟩

def expected (p : Program) (e : Element) : List V :=
  [.object sourceBuffer,number (p.scale*e.bytes),number p.expected]

def aligns (p : Program) :=
  p.scale = 1 + min 1 p.first ∧ p.expected = min 1 p.last - min 1 p.first

theorem matched {p : Program} (ok : aligns p) (e : Element) :
    (arguments p e).values = expected p e := by
  unfold expected
  rw [ok.1,ok.2]
  rfl

def entered (xs : List V) (h : Memory) : Memory :=
  let (self,t) := h.allocate {prototype:=some protoId}
  ⟨t.nodes,⟨h.extra.off,h.extra.log ++ [.produce customId self xs]⟩⟩

def final (p : Program) (e : Element) := entered (arguments p e).values (detach initial)

def slots (e : Element) : TypedArrays.Slots := fun i =>
  if i = 0 then some (sample e).view
  else if i = resultId then some (fresh e 0).view else none

def load (e : Element) (h : Memory) : TypedArrays.Observe := fun i =>
  if i = outputBuffer then (fresh e 0).capacity else (current e h).capacity

def engine (p : Program) (e : Element) : TypedArrays.Species.Ops State where
  select := choice
  construct ctor args h :=
    if ctor = customId then
      let t := entered args.values h
      if args.values = expected p e then some (.normal (.object resultId),t)
      else some (.throwValue TypedSpecies.error,t)
    else none
  slots _ := slots e
  load := load e

structure Creation (p : Program) (e : Element) : Prop where
  selected : SpeciesConstructor.Selected choice (detach initial) 0
    (.normal customId,detach initial)
  prototype : Get inert (detach initial) customId (key "prototype") (.object customId) 2
    (.normal (.object protoId),detach initial)
  allocated : (detach initial).node receiverId = none ∧
    (final p e).node receiverId = some {prototype:=some protoId} ∧ receiverId ≠ resultId
  reported : (arguments p e).values = expected p e
  detached : load e (final p e) sourceBuffer = .detached
  returned : Produced (engine p e) (sample e)
    ((window p).arguments (sample e).view .subarray) (detach initial)
    (.normal (fresh e 0),final p e)
  events : (final p e).extra.log = [.valueOf (.object argument),.detach sourceBuffer,
    .produce customId receiverId (expected p e)]

theorem selected : SpeciesConstructor.Selected choice (detach initial) 0
    (.normal customId,detach initial) :=
  SpeciesConstructor.run_iff.mp rfl

theorem accepted (e : Element) (t : Memory) :
    TypedArrays.validate (slots e) (load e t) (.object resultId) = .normal (fresh e 0) := by
  have present : slots e resultId = some (fresh e 0).view := rfl
  have valid : (fresh e 0).outOfBounds = false :=
    TypedArrays.live_iff.mpr ((TypedArrays.fixed_iff (count:=0) rfl).mpr
      (Nat.le_of_eq (Nat.zero_add _)))
  rw [TypedArrays.read_present present]
  have same : TypedArrays.witness (load e t) resultId (fresh e 0).view = fresh e 0 := rfl
  rw [same,valid]
  rfl

theorem produced {p : Program} (ok : aligns p) (e : Element) :
    Produced (engine p e) (sample e) (arguments p e) (detach initial)
      (.normal (fresh e 0),final p e) := by
  refine .normal selected (.normal (a:=.object resultId) (t:=final p e) ?_ ?_)
  · dsimp only [engine]
    rw [ite_eq_left rfl]
    rw [ite_eq_left (matched ok e)]
    rfl
  · exact Prod.ext (TypedArrays.Species.validated.mpr
      ⟨accepted _ _,⟨⟨0,fresh_length _ _,Nat.zero_le _⟩,rfl⟩⟩) rfl

theorem created {p : Program} (ok : aligns p) (e : Element) : Creation p e := by
  refine ⟨selected,get_iff.mpr rfl,⟨rfl,rfl,by decide⟩,matched ok e,rfl,?_,?_⟩
  · rw [arguments_eq]
    exact produced ok e
  · rw [← matched ok e]
    rfl
end JsProof.Test262.TypedSubDetach

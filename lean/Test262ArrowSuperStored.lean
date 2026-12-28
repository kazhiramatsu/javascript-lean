import Test262ArrowSuperEffects

/-!
An immediate lexical super() can initialize an unbound receiver. In the
escaping case, the assignment and later invocation use ordinary Set and
Get. Only the specified reference failure in BindThisValue is accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowSuper
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open GeneratorMeta (fn flag)
open ObjectBox (World Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain constant)
open SuperCalls (Why Plan Receipt)

/-- The first successful super() binds this. The returned arrow closes
over that same constructor environment. Calling it later runs another
super() with the same newTarget. -/
def enter (f : Frame) (h : World) : Option (ObjectId × World) :=
  match invoke f h with
  | (.normal i,t) => some (i,t)
  | _ => none

theorem enter_iff {f h i t} :
    enter f h = some (i,t) ↔ Invoked f h (.normal i,t) := by
  rw [← invoke_iff]
  constructor
  · intro ok
    unfold enter at ok
    split at ok
    · cases ok; assumption
    · cases ok
  · intro made
    rw [enter,made]

def checkThis (h : World) (i : ObjectId) : Option Unit := guard (binding h = some (.object i))

def publish (h : World) (i : ObjectId) : Option (ObjectId × World) := do
  checkThis h i
  let (f,t) := h.allocate arrow
  let u ← ClassDefault.putField t i "af" (.object f)
  pure (f,u)

structure Published (h : World) (i f : ObjectId) (u : World) : Prop where
  bound : binding h = some (.object i)
  allocated : ∃ t, h.allocate arrow = (f,t) ∧ h.node f = none ∧ t.node f = some arrow ∧
    Objects.Set plain.calls t i (key "af") (.object f) (.object i) t.nodes.length (.normal true,u)

theorem published_iff {h i f u} : publish h i = some (f,u) ↔ Published h i f u := by
  constructor
  · intro ok
    obtain ⟨_,bound,next⟩ := unpack ok
    obtain ⟨_,put,done⟩ := unpack next
    cases Option.some.inj done
    exact ⟨allowed bound,_,rfl,h.allocate_fresh arrow,h.node_allocate arrow,
      ClassDefault.field_iff.mp put⟩
  · rintro ⟨bound,t,allocation,_,_,put⟩
    cases allocation
    exact repack (permit bound) (repack (ClassDefault.field_iff.mpr put) rfl)

def callSaved (owner : Frame) (i f : ObjectId) (h : World) : Option World := do
  let (.normal (.object actual),t) ← Objects.get plain.calls h i (key "af") (.object i)
    h.nodes.length | none
  guard (actual = f)
  let (.stopped .bindThis .reference,u) := invoke (.arrow owner) t | none
  pure u

def Called (owner : Frame) (i f : ObjectId) (h u : World) :=
  ∃ t, Objects.Get plain.calls h i (key "af") (.object i) h.nodes.length
      (.normal (.object f),t) ∧
    Invoked (.arrow owner) t (.stopped .bindThis .reference,u)

theorem called_iff {owner i f h u} :
    callSaved owner i f h = some u ↔ Called owner i f h u := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,read,after⟩ := unpack ok
    cases c with
    | normal v =>
      cases v with
      | object j =>
        obtain ⟨_,g,out⟩ := unpack after
        have same : j = f := allowed g
        cases same
        refine ⟨t,Objects.get_iff.mpr read,invoke_iff.mp ?_⟩
        split at out
        · cases out; assumption
        · cases out
      | _ => cases after
    | _ => cases after
  · rintro ⟨t,read,used⟩
    refine repack (Objects.get_iff.mp read) (repack (permit rfl) ?_)
    rw [invoke_iff.mpr used]; rfl

def escaped (g : Classes) (h : World) : Option World := do
  let (i,t) ← enter g.frame h
  let (f,u) ← publish t i
  callSaved g.frame i f u

def Escaped (g : Classes) (h u : World) :=
  ∃ i t f w, Invoked g.frame h (.normal i,t) ∧ Published t i f w ∧ Called g.frame i f w u

theorem escaped_iff {g h u} : escaped g h = some u ↔ Escaped g h u := by
  constructor
  · intro ok
    obtain ⟨⟨i,t⟩,first,next⟩ := unpack ok
    obtain ⟨⟨f,w⟩,made,last⟩ := unpack next
    exact ⟨i,t,f,w,enter_iff.mp first,published_iff.mp made,called_iff.mp last⟩
  · rintro ⟨i,t,f,w,first,made,last⟩
    exact repack (enter_iff.mpr first) (repack (published_iff.mpr made) (called_iff.mpr last))

def lexicalCall (g : Classes) (h : World) : Option World := do
  let (_,t) := h.allocate arrow
  let (i,u) ← enter (.arrow g.frame) t
  checkThis u i
  pure u

theorem lexicalCall_iff {g h u} :
    lexicalCall g h = some u ↔
    ∃ i, Invoked (.arrow g.frame) (h.allocate arrow).2 (.normal i,u) ∧
      binding u = some (.object i) := by
  constructor
  · intro ok
    obtain ⟨⟨i,t⟩,first,next⟩ := unpack ok
    obtain ⟨_,bound,out⟩ := unpack next
    cases Option.some.inj out
    exact ⟨i,enter_iff.mp first,allowed bound⟩
  · rintro ⟨i,ran,bound⟩
    exact repack (enter_iff.mpr ran) (repack (permit bound) rfl)

end JsProof.Test262.ArrowSuper

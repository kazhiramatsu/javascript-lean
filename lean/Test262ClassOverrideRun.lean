import Test262ClassOverrideShadow

/-!
The empty parent body allocates from newTarget.prototype. The selected
Object branch likewise has a distinct newTarget and no arguments.
Static calls do not allocate a child instance.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassOverride
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)

def Site.make (s : Site) (h : World) :=
  ClassDefault.defaultBuild s.cls.ctor s.base.id (ClassDefault.base .empty) h [] s.cls.ctor

def Built (s : Site) (h : World) (id : ObjectId) (t : World) :=
  ClassDefault.parent s.cls.ctor h = (.ok s.base.id,h) ∧
    ClassDefault.Built .empty h [] s.cls.ctor id t

theorem make_iff {s : Site} {h t : World} {id : ObjectId} :
    s.make h = some (id,t) ↔ Built s h id t := by
  rw [Site.make,ClassDefault.default_iff]
  constructor
  · rintro ⟨base,_,forward,ok⟩
    cases forward
    exact ⟨base,ClassDefault.built_iff.mp ok⟩
  · rintro ⟨base,ok⟩
    exact ⟨base,[],rfl,ClassDefault.built_iff.mpr ok⟩

def receiver (target : Target) (s : Site) (h : World) : Option (ObjectId × World) :=
  if target.isStatic then some (s.cls.ctor,h) else s.make h

def Receives (target : Target) (s : Site) (h : World) (id : ObjectId) (t : World) :=
  if target.isStatic then (s.cls.ctor,h) = (id,t) else Built s h id t

theorem receiver_iff {target : Target} {s : Site} {h t : World} {id : ObjectId} :
    receiver target s h = some (id,t) ↔ Receives target s h id t := by
  unfold receiver Receives
  cases target.isStatic with
  | false => exact make_iff
  | true => exact ⟨Option.some.inj,congrArg some⟩

def invoke (s : Site) (n : Nat) (id : ObjectId) (h : World) (fn self : V) : Option (V × World) := do
  guard (decide (fn = .object s.fn))
  guard (decide (self = .object id))
  return (num n,h)

def observe (target : Target) (s : Site) (h : World) (id : ObjectId) (n want : Nat) :
    Option World := do
  if target = .constructor then return h
  let (.normal fn,t) ← Objects.get plain.calls h id (key target.name) (.object id) h.nodes.length | none
  let (v,t) ← invoke s n id t fn (.object id)
  guard (decide (v = num want))
  return t

def Observed (target : Target) (s : Site) (h : World) (id : ObjectId) (n want : Nat) (t : World) :=
  if target = .constructor then h = t
  else Get plain.calls h id (key target.name) (.object id) h.nodes.length (.normal (.object s.fn),t) ∧
    invoke s n id t (.object s.fn) (.object id) = some (num want,t) ∧ num n = num want

theorem observe_iff {target : Target} {s : Site} {h t : World} {id n want : Nat} :
    observe target s h id n want = some t ↔ Observed target s h id n want t := by
  unfold observe Observed
  split
  · exact ⟨Option.some.inj,congrArg some⟩
  · constructor
    · intro ok
      obtain ⟨⟨out,_⟩,read,ok⟩ := unpack ok
      cases out <;> try cases ok
      obtain ⟨⟨v,_⟩,called,ok⟩ := unpack ok
      obtain ⟨_,seen,done⟩ := unpack ok
      cases done
      have actual := called
      unfold invoke at actual
      obtain ⟨_,identity,actual⟩ := unpack actual
      obtain ⟨_,_,done⟩ := unpack actual
      cases done
      have eq := of_decide_eq_true (guarded seen)
      rw [of_decide_eq_true (guarded identity)] at called read
      exact ⟨Objects.get_iff.mpr read,by rw [← eq];exact called,eq⟩
    · rintro ⟨read,called,_⟩
      refine repack (Objects.get_iff.mp read) (repack called ?_)
      exact repack (by rw [decide_eq_true (Eq.refl _)];rfl) rfl

def trial (target : Target) (n want : Nat) : Option World := do
  let (s,h) ← setup target
  let (id,t) ← receiver target s h
  observe target s t id n want

def Overrode (target : Target) (msg : Text) (n want : Nat) (w : World) :=
  ∃ s h id t, Named s target h msg ∧ Receives target s h id t ∧ Observed target s t id n want w

theorem trial_iff {target : Target} {msg : Text} {n want : Nat} {w : World} :
    trial target n want = some w ↔ Overrode target msg n want w := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,base,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,made,seen⟩ := unpack ok
    exact ⟨_,_,_,_,setup_iff.mp base,receiver_iff.mp made,observe_iff.mp seen⟩
  · rintro ⟨_,_,_,_,base,made,seen⟩
    exact repack (setup_iff.mpr base) (repack (receiver_iff.mpr made) (observe_iff.mpr seen))
end JsProof.Test262.ClassOverride

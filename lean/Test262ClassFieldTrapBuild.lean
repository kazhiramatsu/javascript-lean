import Test262ClassFieldTrapSteps

/-!
The base function is installed before evaluating Script bindings. Class
heritage reads the actual function prototype. A default derived constructor
passes the derived newTarget through to the base. The base creates and
returns a proxy around its fresh this value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldTrap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open Objects.ClassDefinition (Pending Start fillVia FilledVia)
open JsProof.Test262.Runtime (Lexeme)
open CompoundAccess (plain)

structure Context where
  base : ObjectId
  child : ObjectId
  captured : Bool

def initial (logged : Bool) : Option (ObjectId × World) := do
  let (.object base,t) := ObjectBox.generated SuperErrors.initial .undef | none
  let u := put t "ProxyBase" (.object base)
  if logged then
    let (arr,w) ← ObjectBox.literalArray u []
    return (base,put (put w "arr" arr) "expectedTarget" (.primitive .null))
  return (base,u)

def className (logged : Bool) := if logged then "Test" else "Base"

def context (logged : Bool) : Option (Context × World) := do
  let (base,h) ← initial logged
  let (parent,t) ← ClassBuild.extendsParent h base
  let (cls,u) ← ClassBuild.build t (className logged) parent
  let w := put u (className logged) (.object cls.ctor)
  let (.ok parentId,_) := ClassDefault.parent cls.ctor w | none
  guard (decide (parentId = base))
  return (⟨base,cls.ctor,logged⟩,w)

def Introduced (logged : Bool) (c : Context) (w : World) :=
  ∃ h parent t cls u, c.captured = logged ∧ initial logged = some (c.base,h) ∧
    ClassDefinition.Selected (ClassBuild.base c.base) h (.object c.base) (.normal parent,t) ∧
    ClassBuild.build t (className logged) parent = some (cls,u) ∧ cls.ctor = c.child ∧
    w = put u (className logged) (.object cls.ctor) ∧
    ClassDefault.parent c.child w = (.ok c.base,w)

def retained (log : Bool) (target : ObjectId) (h : World) :=
  if log then put h "expectedTarget" (.object target) else h

def make (h : World) (target : ObjectId) : Option (Route × World) := do
  let (handler,u) := h.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}
  let (.object fn,w) := ObjectBox.generated u .undef | none
  let t ← ClassBuild.define w handler (key "defineProperty") (.fresh (.object fn))
  let (proxy,z) := t.allocate {}
  guard (decide (target ≠ proxy))
  return (⟨proxy,target,handler,fn⟩,z)

def baseCall (logged : Bool) (h : World) (args : List V) (newTarget : ObjectId) :
    Option (Route × World) := do
  let (target,t) ← ClassDefault.base .empty h args newTarget
  make (retained logged target t) target

def start (logged : Bool) : Option (Context × World × Route × World) := do
  let (c,h) ← context logged
  let (r,u) ← baseCall logged h [] c.child
  return (c,h,r,u)

def Started (logged : Bool) (c : Context) (h : World) (r : Route) (u : World) :=
  Introduced logged c h ∧ baseCall logged h [] c.child = some (r,u) ∧
    r.target ≠ r.receiver ∧
    ∃ t, ClassDefault.Built .empty h [] c.child r.target t ∧
      make (retained logged r.target t) r.target = some (r,u)

variable {h t : World} {logged : Bool} {r : Route} {c : Context} {target : ObjectId}

theorem context_iff : context logged = some (c,h) ↔ Introduced logged c h := by
  constructor
  · intro ok
    obtain ⟨⟨base,_⟩,began,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,parent,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,made,ok⟩ := unpack ok
    dsimp only at ok
    generalize got : ClassDefault.parent _ _ = status at ok
    obtain ⟨out,_⟩ := status
    cases out <;> try cases ok
    obtain ⟨_,same,done⟩ := unpack ok
    cases done
    have resolved := ClassDefault.same_heap (congrArg Prod.fst got)
    rw [of_decide_eq_true (guarded same)] at resolved
    exact ⟨_,_,_,_,_,rfl,began,ClassBuild.extends_iff.mp parent,made,rfl,rfl,resolved⟩
  · rintro ⟨_,_,_,cls,_,same,began,parent,made,id,rfl,found⟩
    refine repack began (repack (ClassBuild.extends_iff.mpr parent) (repack made ?_))
    rw [← id] at found
    dsimp only
    rw [found]
    refine repack (x := ()) (by rw [decide_eq_true (Eq.refl _)];rfl) ?_
    rw [id,←same]
    rfl

theorem target_identity (ok : make h target = some (r,t)) :
    target = r.target ∧ r.target ≠ r.receiver := by
  unfold make at ok
  dsimp only [ObjectBox.generated] at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,distinct,done⟩ := unpack ok
  cases done
  exact ⟨rfl,of_decide_eq_true (guarded distinct)⟩

theorem start_iff : start logged = some (c,h,r,t) ↔ Started logged c h r t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,beginning,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,built,done⟩ := unpack ok
    cases done
    obtain ⟨⟨_,_⟩,fresh,proxy⟩ := unpack built
    obtain ⟨id,diff⟩ := target_identity proxy
    rw [id] at fresh proxy
    exact ⟨context_iff.mp beginning,built,diff,_,ClassDefault.built_iff.mp fresh,proxy⟩
  · rintro ⟨intro_,built,_⟩
    exact repack (context_iff.mpr intro_) (repack built rfl)
end JsProof.Test262.ClassFieldTrap

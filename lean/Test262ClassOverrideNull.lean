import Test262ClassOverrideRun

/-!
A constructor whose prototype property is null remains the derived
constructor's parent. Its body receives the forwarded argument, stores
it, and assigns the instance field before returning to the derived class.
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

def NullTrial.start (p : NullTrial) : World :=
  let h := put (put SuperErrors.initial "invoked" (flag p.initial)) "instance" .undef
  put h "savedArg" .undef

def NullTrial.initialFn (p : NullTrial) : Option (ObjectId × World) := do
  let (.object id,h) := ObjectBox.generated p.start .undef | none
  let fn ← h.node id
  let fn := fn.put (key "length") (ObjectBox.lengthDescriptor 1)
  let fn := fn.put (key "name") (.data (str "A") false false true)
  return (id,put (h.setNode id fn) "A" (.object id))

def NullTrial.setup (p : NullTrial) : Option (ObjectId × Layout × World) := do
  let (base,h) ← p.initialFn
  let t ← ClassDefault.putField h base "prototype" (.primitive .null)
  let (parent,w) ← ClassBuild.extendsParent t base
  guard (decide (parent = ⟨base,none⟩))
  let (cls,u) ← ClassBuild.build w "C" parent
  return (base,cls,u)

def NullTrial.effects (p : NullTrial) (h : World) (arg : V) :=
  put (put h "invoked" (flag p.assign)) "savedArg" arg

def NullTrial.parentBody (p : NullTrial) : ClassDefault.Build := fun h args target => do
  let (self,t) ← ClassDefault.base .empty h args target
  let t := p.effects t (ClassDefault.argument args)
  let w ← ClassDefault.putField t self "prop" (num p.constant)
  return (self,w)

def NullTrial.make (p : NullTrial) (base : ObjectId) (cls : Layout) (h : World) :=
  ClassDefault.defaultBuild cls.ctor base p.parentBody h [num p.argument] cls.ctor

def NullTrial.run (p : NullTrial) : Option World := do
  let (base,cls,h) ← p.setup
  let (self,t) ← p.make base cls h
  let w := put t "instance" (.object self)
  guard (decide (ObjectBox.lookup w "invoked" = some (flag p.invoked)))
  guard (decide (ObjectBox.lookup w "savedArg" = some (num p.saved)))
  let .object id ← ObjectBox.lookup w "instance" | none
  let (.normal result,z) ← get plain.calls w id (key "prop") (.object id) w.nodes.length | none
  guard (decide (result = num p.field))
  return z

variable {p : NullTrial} {base self : ObjectId} {cls : Layout} {h u t w z : World}

theorem null_parent (ok : p.setup = some (base,cls,h)) :
    ∃ before after mid, p.initialFn = some (base,before) ∧
      Objects.Set plain.calls before base (key "prototype") (.primitive .null)
        (.object base) before.nodes.length (.normal true,after) ∧
      Get plain.calls after base (key "prototype") (.object base) after.nodes.length
        (.normal (.primitive .null),mid) ∧ ClassBuild.build mid "C" ⟨base,none⟩ = some (cls,h) := by
  obtain ⟨⟨_,_⟩,init,ok⟩ := unpack ok
  obtain ⟨_,set,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,selected,ok⟩ := unpack ok
  obtain ⟨_,valid,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,built,done⟩ := unpack ok
  cases done
  cases of_decide_eq_true (guarded valid)
  obtain ⟨v,get,result⟩ := ClassBuild.parent_get selected
  refine ⟨_,_,_,init,ClassDefault.field_iff.mp set,?_,built⟩
  cases v with
  | primitive x => cases x <;> cases result;exact get
  | _ => cases result

def Invoked (p : NullTrial) (base : ObjectId) (cls : Layout) (h : World) (self : ObjectId) (t : World) :=
  ClassDefault.parent cls.ctor h = (.ok base,h) ∧
  ∃ u, ClassDefault.Built .empty h [num p.argument] cls.ctor self u ∧
    let w := p.effects u (num p.argument)
    Objects.Set plain.calls w self (key "prop") (num p.constant) (.object self) w.nodes.length
      (.normal true,t)

theorem invoke_iff : p.make base cls h = some (self,t) ↔ Invoked p base cls h self t := by
  rw [NullTrial.make,ClassDefault.default_iff]
  constructor
  · rintro ⟨found,_,forward,ran⟩
    cases forward
    obtain ⟨⟨_,_⟩,built,ran⟩ := unpack ran
    obtain ⟨_,set,done⟩ := unpack ran
    cases done
    exact ⟨found,_,ClassDefault.built_iff.mp built,ClassDefault.field_iff.mp set⟩
  · rintro ⟨found,_,built,set⟩
    exact ⟨found,_,rfl,repack (ClassDefault.built_iff.mpr built)
      (repack (ClassDefault.field_iff.mpr set) rfl)⟩

def PassedNull (p : NullTrial) (z : World) :=
  ∃ base cls h self t, p.setup = some (base,cls,h) ∧ Invoked p base cls h self t ∧
    let w := put t "instance" (.object self)
    ObjectBox.lookup w "invoked" = some (flag p.invoked) ∧
    ObjectBox.lookup w "savedArg" = some (num p.saved) ∧
    ObjectBox.lookup w "instance" = some (.object self) ∧
    Get plain.calls w self (key "prop") (.object self) w.nodes.length (.normal (num p.field),z)

theorem null_iff : p.run = some z ↔ PassedNull p z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_,_⟩,setup,ok⟩ := unpack ok
    obtain ⟨⟨self,t⟩,made,ok⟩ := unpack ok
    obtain ⟨_,invoked,ok⟩ := unpack ok
    obtain ⟨_,saved,ok⟩ := unpack ok
    obtain ⟨v,same,ok⟩ := unpack ok
    change some (.object self : V) = some v at same
    cases same
    obtain ⟨⟨tag,_⟩,read,ok⟩ := unpack ok
    cases tag <;> try cases ok
    obtain ⟨_,valid,done⟩ := unpack ok
    cases done
    rw [of_decide_eq_true (guarded valid)] at read
    exact ⟨_,_,_,self,t,setup,invoke_iff.mp made,of_decide_eq_true (guarded invoked),
      of_decide_eq_true (guarded saved),rfl,get_iff.mpr read⟩
  · rintro ⟨_,_,_,_,_,setup,made,invoked,saved,same,get⟩
    unfold NullTrial.run
    refine repack setup (repack (invoke_iff.mpr made) ?_)
    refine repack (by rw [decide_eq_true invoked];rfl) (repack (by rw [decide_eq_true saved];rfl) ?_)
    refine repack same (repack (get_iff.mp get) ?_)
    exact repack (by rw [decide_eq_true (Eq.refl _)];rfl) rfl
end JsProof.Test262.ClassOverride

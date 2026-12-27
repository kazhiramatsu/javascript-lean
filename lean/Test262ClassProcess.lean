import Test262ClassScheduleSyntax

/-!
Shared two-phase class field execution. Programs supply their closed
expression language and evaluation rules. The class and instance
bindings are installed only after their respective initializations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassProcess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Field Pending Captured Filled capture fill stage)
open ClassStatic (blank)
open CompoundAccess (constant)

structure Runner (A : Type) where
  hooks : Objects.Compound.Property.Hooks State
  name : ClassDefinition.Eval State A
  init : ClassDefinition.Start State A

structure Site where
  cls : Layout
  obj : ObjectId

variable {A : Type}

def selected (stat : Bool) (ps : List (Pending A)) := ps.filter (fun p => p.isStatic == stat)

def Runner.keys (r : Runner A) (h : World) (items : List (Field A)) :
    Option (List (Pending A) × World) := do
  let (.normal ps,t) ← capture r.hooks r.name h items | none
  return (ps,t)

def Runner.apply (r : Runner A) (stat : Bool) (id : ObjectId) (h : World)
    (ps : List (Pending A)) : Option World := do
  let (.normal (),t) ← stage stat r.init id h ps | none
  return t

def Runner.run (r : Runner A) (h : World) (xs : List (Field A)) : Option (Site × World) := do
  let (cls,t) ← blank h "C"
  let (ps,u) ← r.keys t xs
  let w ← r.apply true cls.ctor u ps
  let (obj,start) ← ClassDefault.base .empty (put w "C" (.object cls.ctor)) [] cls.ctor
  let last ← r.apply false obj start ps
  return (⟨cls,obj⟩,put last "c" (.object obj))

def Finished (r : Runner A) (h : World) (xs : List (Field A)) (s : Site) (z : World) :=
  ∃ t ps u w start last,
    blank h "C" = some (s.cls,t) ∧ Captured r.hooks r.name t xs ps u ∧
    Filled r.init s.cls.ctor u (selected true ps) w ∧
    ClassDefault.Built .empty (put w "C" (.object s.cls.ctor)) [] s.cls.ctor s.obj start ∧
    Filled r.init s.obj start (selected false ps) last ∧ z = put last "c" (.object s.obj)

variable {r : Runner A} {h t : World} {xs : List (Field A)} {ps : List (Pending A)}
  {id : ObjectId} {stat : Bool} {s : Site}

theorem keys_iff : r.keys h xs = some (ps,t) ↔ Captured r.hooks r.name h xs ps t := by
  constructor
  · intro ok
    obtain ⟨⟨tag,_⟩,ran,done⟩ := unpack ok
    cases tag <;> cases done
    exact ClassDefinition.captured_iff.mp ran
  · intro ok
    exact repack (ClassDefinition.captured_iff.mpr ok) rfl

theorem apply_iff : r.apply stat id h ps = some t ↔ Filled r.init id h (selected stat ps) t := by
  constructor
  · intro ok
    obtain ⟨⟨tag,_⟩,ran,done⟩ := unpack ok
    cases tag <;> cases done
    exact ClassDefinition.filled_iff.mp ran
  · intro ok
    exact repack (ClassDefinition.filled_iff.mpr ok) rfl

theorem run_iff : r.run h xs = some (s,t) ↔ Finished r h xs s t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,cls,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,names,ok⟩ := unpack ok
    obtain ⟨_,stat,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,made,ok⟩ := unpack ok
    obtain ⟨_,fields,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,_,_,_,cls,keys_iff.mp names,apply_iff.mp stat,ClassDefault.built_iff.mp made,
      apply_iff.mp fields,rfl⟩
  · rintro ⟨_,_,_,_,_,_,cls,names,stat,made,fields,rfl⟩
    refine repack cls (repack (keys_iff.mpr names) (repack (apply_iff.mpr stat)
      (repack (ClassDefault.built_iff.mpr made) (repack (apply_iff.mpr fields) ?_))))
    rfl

theorem Finished.once (ok : Finished r h xs s t) :
    ∃ before ps after, blank h "C" = some (s.cls,before) ∧
      r.keys before xs = some (ps,after) ∧
      xs.map (fun e => (e.isStatic,e.init)) = ps.map (fun e => (e.isStatic,e.init)) ∧
      (∀ other w, r.keys before xs = some (other,w) → ps = other ∧ after = w) := by
  obtain ⟨before,ps,after,_,_,_,cls,names,_⟩ := ok
  have saved := keys_iff.mpr names
  refine ⟨_,_,_,cls,saved,names.initializers,?_⟩
  intro other w alt
  cases Option.some.inj (saved.symm.trans alt)
  exact ⟨rfl,rfl⟩
end JsProof.Test262.ClassProcess

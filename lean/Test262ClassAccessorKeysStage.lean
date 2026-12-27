import Test262ClassAccessorKeysRead

/-!
Build the ordinary class before any computed name. Resolve the key after
resumption or expression evaluation. Each successful definition allocates
one closure and leaves Script variables unchanged. The getter and setter
have fixed source bodies, executed only by the later accessor call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassAccessorKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open ClassStatic (StateAfter)
open JsProof.Test262.Runtime (Lexeme)

structure Stage where
  cls : Layout
  after : StateAfter

def Stage.heap (s : Stage) := s.after.heap
def Stage.change (s : Stage) (h : World) : Stage := ⟨s.cls,{s.after with heap := h}⟩
def Stage.publish (s : Stage) := s.change (put s.heap "C" (.object s.cls.ctor))
def Stage.holder (s : Stage) (shared : Bool) :=
  if shared then s.cls.ctor else s.cls.prototype

def start (name : String) (h : World) : Option Stage := do
  let (c,t) ← ClassBuild.build h name ClassStatic.ordinaryParent
  return ⟨c,⟨t,[]⟩⟩

def Started (name : String) (h : World) (s : Stage) :=
  ∃ cls t, ClassBuild.build h name ClassStatic.ordinaryParent = some (cls,t) ∧
    s = ⟨cls,⟨t,[]⟩⟩

def make (kind : ClassStatic.Kind) (x : Text) : ClassStatic.Element :=
  ⟨.fixed x,.fn kind .empty⟩

def install (s : Stage) (shared : Bool) (kind : ClassStatic.Kind) (value : V) :
    Option Stage := do
  let (.normal (.string label),t) ← plain.toKey s.heap value | none
  let (.normal _,result) ← ClassStatic.define (s.change t).after
    (s.holder shared) (make kind label) | none
  return ⟨s.cls,result⟩

def Installed (s : Stage) (shared : Bool) (kind : ClassStatic.Kind) (value : V) (u : Stage) :=
  ∃ label t v, plain.toKey s.heap value = some (.normal (.string label),t) ∧
    ClassStatic.Defines (s.change t).after (s.holder shared) (make kind label)
      (.normal v) u.after ∧ u.cls = s.cls

variable {s u : Stage} {h : World} {name : String} {shared : Bool}
  {kind : ClassStatic.Kind} {v : V}

theorem started_iff : start name h = some s ↔ Started name h s := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,built,done⟩ := unpack ok
    cases done
    exact ⟨_,_,built,rfl⟩
  · rintro ⟨_,_,built,rfl⟩
    exact repack built rfl

theorem install_iff :
    install s shared kind v = some u ↔ Installed s shared kind v u := by
  constructor
  · intro ok
    obtain ⟨⟨out,_⟩,key,ok⟩ := unpack ok
    cases out with
    | normal k =>
      cases k with
      | string label =>
        obtain ⟨⟨out,_⟩,ran,done⟩ := unpack ok
        cases out <;> cases done
        exact ⟨_,_,_,key,ClassStatic.define_iff.mp ran,rfl⟩
      | _ => cases ok
    | _ => cases ok
  · rintro ⟨_,_,_,key,ran,same⟩
    exact repack key (repack (ClassStatic.define_iff.mpr ran) (by cases u;cases same;rfl))

theorem Installed.closure (ok : Installed s shared kind v u) :
    ∃ id, u.after.functions = ⟨id,kind,.empty⟩ :: s.after.functions := by
  obtain ⟨_,_,_,_,⟨_,_,_,added⟩,_⟩ := ok
  exact ⟨_,added.symm⟩

theorem Installed.locals (ok : Installed s shared kind v u) :
    ∃ t x, plain.toKey s.heap v = some (.normal (.string x),t) ∧ u.heap.extra = t.extra := by
  obtain ⟨_,_,_,key,ran,_⟩ := ok
  exact ⟨_,_,key,ran.pure⟩
end JsProof.Test262.ClassAccessorKeys

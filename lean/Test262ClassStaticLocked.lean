import Test262ClassStaticSetup

/-!
Concrete class construction produces an immutable prototype property.
Every admitted static descriptor collides when its evaluated key is
prototype. The proof locates the real constructor node before installation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassStatic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Properties (Fields Applies)

def blank (h : World) (name : String) := ClassBuild.build h name ordinaryParent

def Attempt.className (a : Attempt) := if a.expression then "" else "C"

variable {h w t : World} {cls : Layout} {a : Attempt} {next : StateAfter}

theorem immutable {name : String} (built : blank h name = some (cls,t)) :
    ∃ o, t.node cls.ctor = some o ∧
      o.own (key "prototype") = some (.data (.object cls.prototype) false false false) := by
  obtain ⟨_,_,_,ctor,_⟩ := ClassBuild.built built
  exact ⟨_,ctor,Object.own_put _ _ _⟩

theorem forced (built : blank h a.className = some (cls,t))
    (name : a.element.name.resolve t = some (key "prototype")) :
    define {heap := t} cls.ctor a.element =
      some (.typeError,(a.element.body.prepare {heap := t}).2) := by
  obtain ⟨o,node,hit⟩ := immutable built
  let s : StateAfter := {heap := t}
  have conflict := ClassDefinition.locked
    (preserved (s := s) node a.element.body) hit rfl (prepared s a.element.body).1
  exact repack name (repack conflict rfl)

def Attempt.run (a : Attempt) (h : World) : Option World := do
  let (cls,t) ← blank h a.className
  guard (decide (a.element.name.resolve t = some (key "prototype")))
  let (.typeError,next) ← define {heap := t} cls.ctor a.element | none
  return next.heap

def Attempt.Caught (a : Attempt) (h w : World) :=
  ∃ cls t, blank h a.className = some (cls,t) ∧
    a.element.name.resolve t = some (key "prototype") ∧
    let next := (a.element.body.prepare {heap := t}).2
    Defines {heap := t} cls.ctor a.element .typeError next ∧ next.heap = w ∧ w.extra = t.extra

theorem attempt_iff : a.run h = some w ↔ a.Caught h w := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,start,ok⟩ := unpack ok
    obtain ⟨_,seen,ok⟩ := unpack ok
    have name := of_decide_eq_true (guarded seen)
    have failed := forced (a := a) start name
    obtain ⟨r,ran,done⟩ := unpack ok
    cases Option.some.inj (failed.symm.trans ran)
    cases done
    exact ⟨_,_,start,name,define_iff.mp failed,rfl,(define_iff.mp failed).pure⟩
  · rintro ⟨_,_,start,name,ran,rfl,_⟩
    unfold Attempt.run
    exact repack start (repack (by rw [decide_eq_true name];rfl)
      (repack (define_iff.mpr ran) rfl))

def initial : Option Text → World
  | none => ObjectBox.initial
  | some name => put ObjectBox.initial "x" (.primitive (.text name))

def locked (h : World) : List Attempt → Option World
  | [] => some h
  | a::rest => do locked (← a.run h) rest

inductive Locked : World → List Attempt → World → Prop where
  | done {h : World} : Locked h [] h
  | next {a : Attempt} {h w t : World} :
    a.Caught h w → Locked w rest t → Locked h (a::rest) t

theorem locked_iff {xs : List Attempt} : locked h xs = some t ↔ Locked h xs t := by
  induction xs generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro ok;cases ok;rfl
  | cons a xs ih =>
    constructor
    · intro ok
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .next (attempt_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with | next first rest => exact repack (attempt_iff.mpr first) (ih.mpr rest)
end JsProof.Test262.ClassStatic

import SuperCall

/-!
Default derived construction, ECMA-262 2025 ClassDefinitionEvaluation.
The incoming list is already evaluated. No user-visible iterator or
derived body binding is run. Reuse the lookup, construct and instance
element stages of SuperCall through two silent transitions.
-/
set_option backward.match.sparseCases false
namespace JsProof.DefaultDerived
open SuperCall

structure Methods (S E C A V : Type) where
  parent : S → Reply S E C
  constructor : C → Bool
  typeError : E
  construct : S → C → A → C → Reply S E V
  elements : S → V → Reply S E Unit

variable {S E C A V : Type}

def Methods.ops (m : Methods S E C A V) (args : A) : Ops S E C A V where
  lookup := m.parent
  arguments h := (.ok args,h)
  constructor := m.constructor
  typeError := m.typeError
  construct := m.construct
  bindThis h _ := (.ok (),h)
  elements := m.elements

def run (m : Methods S E C A V) (args : A) (newTarget : C) (h : S) :=
  SuperCall.run (m.ops args) newTarget h

def Returned (m : Methods S E C A V) (args : A) (newTarget : C) (h : S) (obj : V) (w : S) :=
  ∃ parent t u, m.parent h = (.ok parent,t) ∧ m.constructor parent = true ∧
    m.construct t parent args newTarget = (.ok obj,u) ∧ m.elements u obj = (.ok (),w)

variable {m : Methods S E C A V} {args : A} {newTarget : C} {h w : S} {obj : V}

theorem returned_iff : run m args newTarget h = (.normal obj,w) ↔
    Returned m args newTarget h obj w := by
  unfold run
  rw [SuperCall.run_iff]
  constructor
  · intro ok
    cases ok with
    | normal lookup arguments ctor construct silent elements =>
      dsimp only [Methods.ops] at arguments silent
      cases arguments
      cases silent
      exact ⟨_,_,_,lookup,ctor,construct,elements⟩
  · rintro ⟨_,_,_,lookup,ctor,construct,elements⟩
    exact .normal lookup rfl ctor construct rfl elements

theorem rejected {parent : C} {t : S} (found : m.parent h = (.ok parent,t))
    (no : m.constructor parent = false) :
    run m args newTarget h = (.stopped .invalid m.typeError,t) :=
  SuperCall.run_iff.mpr (.invalid found rfl no)

theorem elements_error {parent : C} {t u : S} {e : E} (found : m.parent h = (.ok parent,t))
    (yes : m.constructor parent = true) (built : m.construct t parent args newTarget = (.ok obj,u))
    (failed : m.elements u obj = (.error e,w)) :
    run m args newTarget h = (.initializer obj e,w) :=
  SuperCall.run_iff.mpr (.elements found rfl yes built rfl failed)

end JsProof.DefaultDerived

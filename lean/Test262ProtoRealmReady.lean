import Test262ProtoRealm

/-!
The complete signature judgement is independent of the expected
prototype. Every accepted Reflect call admits a corresponding derivation
whose fallback is fixed by its target, including the bound-function case.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProtoRealm
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Ready : Callee → Inputs → Plan → Prop where
  | simple {f : Intrinsic} : f.simple = true → Ready (.builtin f) .empty (.simple f)
  | emptyArray : Ready (.builtin .array) .empty (.array 0 [])
  | length : n < 4294967296 → Ready (.builtin .array) (.length n) (.array n [])
  | pair : Ready (.builtin .array) (.strings a b) (.array 2 [a,b])
  | timestamp : Ready (.builtin .date) (.length n) (.timestamp n)
  | calendar : Ready (.builtin .date) (.yearMonth a b) (.calendar a b)
  | aggregate : Ready (.builtin .aggregateError) .emptyArray .aggregate
  | view : Ready (.builtin .dataView) (.view s) (.view s)
  | promise : Ready (.builtin .promise) .executor .promise
  | iterator : Ready (.builtin .iterator) (.length n) (.iterator n)
  | cleanup : Ready (.builtin .finalizationRegistry) .callback .cleanup
  | weakRef : Ready (.builtin .weakRef) .emptyObject .weakRef
  | generator : Ready (.generator r) .empty (.generator r)
  | bound : Ready .bound .empty .bound
  | proxy : Ready .proxy .empty .proxy

def Callee.fallback : Callee → Intrinsic
  | .bound | .proxy => .object
  | .generator _ => .generatorFunction
  | .builtin f => f

theorem Ready.fallback {target inputs p} (ok : Ready target inputs p) :
    p.fallback = target.fallback := by cases ok <;> rfl

theorem ready_empty {target p} (ok : noArguments target = some p) : Ready target .empty p := by
  cases target with
  | bound => cases ok; exact .bound
  | proxy => cases ok; exact .proxy
  | generator => cases ok; exact .generator
  | builtin f =>
    rw [noArguments] at ok
    by_cases array : f = .array
    · subst f
      cases ok
      exact .emptyArray
    · rw [ite_eq_right array] at ok
      cases yes : f.simple <;> rw [yes] at ok <;> cases ok
      exact .simple yes

theorem ready_length {target n p} (ok : prepare target (.length n) = some p) :
    Ready target (.length n) p := by
  cases target with
  | generator | bound | proxy => cases ok
  | builtin f =>
    cases f
    case array =>
      by_cases small : n < 4294967296
      · rw [array_ok small] at ok
        cases ok
        exact .length small
      · rw [array_invalid (Nat.le_of_not_gt small)] at ok
        cases ok
    case date => cases ok; exact .timestamp
    case iterator => cases ok; exact .iterator
    all_goals cases ok

theorem prepare_iff {target inputs p} : prepare target inputs = some p ↔ Ready target inputs p := by
  constructor
  · intro ok
    cases inputs
    case empty => exact ready_empty ok
    case length => exact ready_length ok
    all_goals
      cases target
      case builtin f =>
        cases f <;> cases ok <;> constructor
      all_goals cases ok
  · intro ok
    cases ok
    case simple f yes =>
      have notArray : f ≠ .array := by
        intro eq
        subst f
        cases yes
      change noArguments (.builtin f) = _
      rw [noArguments,ite_eq_right notArray,yes]
      rfl
    case length small => exact array_ok small
    all_goals rfl

theorem ready_reflect {h : World} {x args p} :
    h.plan (.reflect x args) = some p ↔
    ∃ f a, h.callee x = some f ∧ h.inputs args = some a ∧ Ready f a p := by
  rw [World.plan]
  constructor
  · intro ok
    obtain ⟨f,ctor,ok⟩ := unpack ok
    obtain ⟨a,inputs,ok⟩ := unpack ok
    exact ⟨f,a,ctor,inputs,prepare_iff.mp ok⟩
  · rintro ⟨f,a,ctor,inputs,ready⟩
    refine repack ctor ?_
    exact repack inputs (prepare_iff.mpr ready)

theorem reflected {h d x name args actor observed expected e t}
    (ok : Step h (.compare d x (.reflect name args) actor observed expected) ([e],t)) :
    ∃ f a, h.callee name = some f ∧ h.inputs args = some a ∧ Ready f a e.product.plan ∧
      t.get observed = some (.product e.product) ∧
      t.expected expected = some e.product.parent ∧
      ∀ call, Select call e.actor f.fallback e.product.parent := by
  cases ok with
  | compare active plan made saved actual want =>
    obtain ⟨f,a,ctor,inputs,ready⟩ := ready_reflect.mp plan
    cases made with
    | result hit =>
      refine ⟨f,a,ctor,inputs,ready,actual,want,?_⟩
      intro call
      rw [← ready.fallback]
      exact hit call
end JsProof.Test262.ProtoRealm

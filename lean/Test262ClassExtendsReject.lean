import Test262ClassExtendsRealm

/-!
The executable and inductive judgments for expected class definition
failures. A failed setup, unsupported read or thrown Test262Error cannot
serve as evidence for a TypeError assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassExtends
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Callable Constructible)
open ObjectBox (Brand)

def expect (ops : Heritage State) (h : World) (v : V) (e : Expected) : Option World := do
  let (out,t) ← ClassDefinition.select ops h v
  guard (e.accepts out)
  return t

def Rejected (ops : Heritage State) (h : World) (v : V) (e : Expected) (t : World) :=
  e = .type ∧ ClassDefinition.Selected ops h v (.typeError,t)

variable {ops : Heritage State} {h t w z : World} {v : V} {e : Expected} {r : Rejection} {f : Fn}

theorem expect_iff : expect ops h v e = some t ↔ Rejected ops h v e t := by
  constructor
  · intro ok
    obtain ⟨⟨out,u⟩,selected,ok⟩ := unpack ok
    obtain ⟨_,caught,done⟩ := unpack ok
    cases done
    obtain ⟨expected,rfl⟩ := catches_iff.mp (guarded caught)
    exact ⟨expected,ClassDefinition.select_iff.mp selected⟩
  · rintro ⟨rfl,selected⟩
    exact repack (ClassDefinition.select_iff.mpr selected) rfl

def Rejection.run (r : Rejection) (h : World) : Option World := do
  let f ← r.subject.make h
  let w ← r.poison.prepare f
  expect (r.ops f) w (.object f.self) r.expected

def Attempt (r : Rejection) (h t : World) :=
  ∃ f w, r.subject.make h = some f ∧ r.poison.prepare f = some w ∧
    Rejected (r.ops f) w (.object f.self) r.expected t

theorem rejection_iff : r.run h = some t ↔ Attempt r h t := by
  constructor
  · intro ok
    obtain ⟨_,made,ok⟩ := unpack ok
    obtain ⟨_,prepared,ok⟩ := unpack ok
    exact ⟨_,_,made,prepared,expect_iff.mp ok⟩
  · rintro ⟨_,_,made,prepared,rejected⟩
    exact repack made (repack prepared (expect_iff.mpr rejected))

theorem Attempt.skipped (ok : Attempt r h t) (no : ¬ Constructible r.subject.callable) :
    r.expected = .type ∧ ∃ f, r.subject.make h = some f ∧ r.poison.prepare f = some t ∧
      ∀ read : ClassDefinition.Reader State,
        ClassDefinition.select (r.subject.callable.ops f.self Brand.function.prototype read) t
          (.object f.self) = some (.typeError,t) := by
  obtain ⟨f,w,made,prepared,expected,rejected⟩ := ok
  have skip := ClassDefinition.no_get no f.self Brand.function.prototype (r.read f) w
  have eq := Option.some.inj ((ClassDefinition.select_iff.mpr rejected).symm.trans skip)
  cases eq
  exact ⟨expected,f,made,prepared,fun _ => ClassDefinition.no_get no _ _ _ _⟩

theorem Attempt.read (ok : Attempt r h t) (yes : Constructible r.subject.callable) :
    r.expected = .type ∧ ∃ f w, r.subject.make h = some f ∧ r.poison.prepare f = some w ∧
    ((r.read f w f.self = some (.typeError,t)) ∨
      ∃ v, r.read f w f.self = some (.normal v,t) ∧ ClassDefinition.checked f.self v = .typeError) := by
  obtain ⟨f,w,made,prepared,expected,rejected⟩ := ok
  refine ⟨expected,f,w,made,prepared,?_⟩
  have yes : (r.ops f).constructor f.self = true := (ClassDefinition.gate_exact _ _ _).mpr yes
  rw [ClassDefinition.Selected,yes] at rejected
  rcases rejected with ⟨bad,_⟩|⟨_,flow⟩
  · cases bad
  · cases flow with
    | failed read => exact .inl read
    | normal read eq =>
      obtain ⟨status,same⟩ := Prod.mk.inj eq
      cases same
      exact .inr ⟨_,read,status⟩

def attempts (h : World) : List Rejection → Option World
  | [] => some h
  | r::rs => do attempts (← r.run h) rs

inductive Attempts : World → List Rejection → World → Prop where
  | nil {h : World} : Attempts h [] h
  | cons {r : Rejection} {h t w : World} : Attempt r h t → Attempts t rs w → Attempts h (r::rs) w

theorem attempts_iff {rs : List Rejection} : attempts h rs = some w ↔ Attempts h rs w := by
  induction rs generalizing h with
  | nil =>
    constructor
    · intro eq;cases eq;exact .nil
    · intro ok;cases ok;rfl
  | cons r rs ih =>
    constructor
    · intro ok
      obtain ⟨_,step,rest⟩ := unpack ok
      exact .cons (rejection_iff.mp step) (ih.mp rest)
    · intro ok
      cases ok with | cons step rest => exact repack (rejection_iff.mpr step) (ih.mpr rest)
end JsProof.Test262.ClassExtends

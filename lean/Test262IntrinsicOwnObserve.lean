import Test262IntrinsicOwnPublish

/-!
Compare distinct source operands. A value assertion rereads the original own
data property after descriptor publication. A getter identity can only be observed
via typeof, with callability supplied by the well-formed accessor hypothesis.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicOwn
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def bitmap : Part → Bool
  | .writable | .enumerable | .configurable => true
  | _ => false

def Assertion.check (site : Address) (d : Descriptor) : Assertion → Bool
  | .reference expected =>
    match d with
    | .data .. => decide (site = expected)
    | _ => false
  | .bit f b => bitmap f && decide (contents d f = some (flag b))
  | .present f b => decide ((contents d f).isSome = b)
  | .setter v => decide (contents d .setter = some v)
  | .getterType text =>
    match d with
    | .accessor (some _) .. => decide (text = GeneratorMeta.ascii "function")
    | _ => false

variable {site : Address} {d : Descriptor} {s : Shape}

theorem Assertion.parametric (a : Assertion) (site : Address) (matched : s.Matches d) :
    a.check site d = a.check site s.sample := by
  cases s with
  | data =>
    obtain ⟨_,rfl⟩ := matched
    cases a with
    | bit f | present f => cases f <;> rfl
    | _ => rfl
  | getter =>
    obtain ⟨_,rfl⟩ := matched
    cases a with
    | bit f | present f => cases f <;> rfl
    | _ => rfl

def WellFormed (callable : ObjectId → Prop) (d : Descriptor) : Prop :=
  ∀ g s e c, d = .accessor (some g) s e c → callable g

variable {S : Type}

def Assertion.Observed (site : Address) (callable : ObjectId → Prop)
    (h : Heap S) (i j : ObjectId) : Assertion → Prop
  | .reference expected => site = expected ∧
    ∃ v, Reads h i expected.key v ∧ Reads h j Part.value.key v
  | .bit f b => Reads h j f.key (flag b)
  | .present f b => Present h j f.key b
  | .setter v => Reads h j Part.setter.key v
  | .getterType text =>
    ∃ g, Reads h j Part.getter.key (.object g) ∧ callable g ∧ text = GeneratorMeta.ascii "function"

variable {h : Heap S} {i j proto : ObjectId} {callable : ObjectId → Prop}

theorem member {f v} (node : h.node j = some (materialize proto d))
    (present : contents d f = some v) : Reads h j f.key v := by
  refine reads (w := true) (e := true) (c := true) node ?_
  rw [materialized,present];rfl

theorem Assertion.observed {a : Assertion} (own : HasSlot h i site.key d)
    (node : h.node j = some (materialize proto d)) (valid : WellFormed callable d)
    (ok : a.check site d = true) : a.Observed site callable h i j := by
  cases a with
  | reference expected =>
    cases d with
    | data v w e c =>
      have same : site = expected := of_decide_eq_true ok
      subst expected
      exact ⟨rfl,v,own.read,member node (f := .value) rfl⟩
    | accessor => cases ok
  | bit f b => exact member node (f := f) (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2)
  | present f b =>
    refine ⟨_,node,?_⟩
    rw [materialized]
    have same : (contents d f).isSome = b := of_decide_eq_true ok
    rw [← same];cases contents d f <;> rfl
  | setter v => exact member node (f := .setter) (of_decide_eq_true ok)
  | getterType text =>
    cases d with
    | data => cases ok
    | accessor g setter e c =>
      cases g with
      | none => cases ok
      | some getter =>
        exact ⟨getter,member node (f := .getter) rfl,valid getter setter e c rfl,of_decide_eq_true ok⟩

inductive Observed (site : Address) (callable : ObjectId → Prop)
    (h : Heap S) (i j : ObjectId) : List Assertion → Prop where
  | done : Observed site callable h i j []
  | next : Assertion.Observed site callable h i j a → Observed site callable h i j tail →
      Observed site callable h i j (a::tail)

theorem observed {xs : List Assertion} (matched : s.Matches d)
    (own : HasSlot h i site.key d) (node : h.node j = some (materialize proto d))
    (valid : WellFormed callable d) (ok : xs.all (Assertion.check site s.sample) = true) :
    Observed site callable h i j xs := by
  induction xs with
  | nil => exact .done
  | cons a tail ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .next (Assertion.observed own node valid ((a.parametric site matched).trans ok.1)) (ih ok.2)
end JsProof.Test262.IntrinsicOwn

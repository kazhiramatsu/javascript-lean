import Test262IntrinsicTypeRules

/-!
Use every explicit operand. Publishing an alias writes the declared own
global slot and re-reads it. The direct source does not mutate the heap.
A second comparison re-reads its operand and excludes canonical NaN.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicType
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntrinsicOwn (HasSlot slot Reads Published publish)

variable {S : Type}

def Declared (h : Heap S) (gl : ObjectId) (c : Claim) : Prop :=
  ∀ x, c.alias = some x → HasSlot h gl (key x) (slot .undef)

def Initialized (h t : Heap S) (gl : ObjectId) (c : Claim) (v : V) : Prop :=
  match c.alias with
  | none => t = h
  | some x => Published h t gl (key x) v

def Operand (t : Heap S) (gl : ObjectId) (c : Claim) (v : V) : Prop :=
  match c.alias with
  | none => Resolves t gl c.source v
  | some x => Reads t gl (key x) v

def Ran (h : Heap S) (gl : ObjectId) (calls : Callability) (v : V) (p : Program) : Prop :=
  ∃ t, Initialized h t gl p.claim v ∧ Operand t gl p.claim v ∧
    Observed t calls p.claim.probe v p.claim.expected ∧
    (p.notNaN = true → Operand t gl p.claim v ∧ v ≠ .primitive (.number .nan))

def Program.Executes (p : Program) (s : Shape) : Prop :=
  ∀ (T : Type) (h : Heap T) (gl : ObjectId) (calls : Callability) (v : V),
    Resolves h gl p.claim.source v → Live h gl calls s v → Declared h gl p.claim →
      Ran h gl calls v p

structure Approved (p : Program) (s : Shape) : Prop where
  site : p.site = some s
  separate : p.claim.separate = true
  answer : s.answer p.claim.probe = some p.claim.expected
  constant : p.notNaN = true → s.constant = true

def Program.Success (p : Program) : Prop := ∃ s, Approved p s ∧ p.Executes s

variable {p : Program} {s : Shape} {gl : ObjectId} {v : V} {calls : Callability} {h : Heap S}

theorem Approved.direct (ok : Approved p s) (direct : p.claim.alias = none)
    (path : Resolves h gl p.claim.source v) (live : Live h gl calls s v) :
    Operand h gl p.claim v ∧ Observed h calls p.claim.probe v p.claim.expected := by
  rw [Operand,direct]
  exact ⟨path,live.observed ok.answer⟩

theorem Approved.executes (ok : Approved p s) : p.Executes s := by
  intro T heap global callable value path live vars
  have excluded := fun h => live.not_nan (ok.constant h)
  cases bind : p.claim.alias with
  | none =>
    have read := ok.direct bind path live
    exact ⟨heap,by rw [Initialized,bind],read.1,read.2,fun h => ⟨read.1,excluded h⟩⟩
  | some x =>
    obtain ⟨post,pub⟩ := publish (vars x bind) value
    have ready : Operand post global p.claim value := by
      rw [Operand,bind]
      exact pub.ready.read
    exact ⟨post,by rw [Initialized,bind]; exact pub,ready,(live.after pub).observed ok.answer,
      fun h => ⟨ready,excluded h⟩⟩

theorem check_iff : p.check = true ↔ p.Success := by
  constructor
  · intro same
    rw [Program.check] at same
    cases found : p.site with
    | none => rw [found] at same; cases same
    | some s =>
      rw [found] at same
      change (p.claim.agrees s && (!p.notNaN || s.constant)) = true at same
      rw [Claim.agrees,Bool.and_eq_true,Bool.and_eq_true] at same
      have ok : Approved p s := by
        refine ⟨found,same.1.1,of_decide_eq_true same.1.2,?_⟩
        intro positive
        rw [positive] at same
        exact same.2
      exact ⟨s,ok,ok.executes⟩
  · rintro ⟨s,ok,_⟩
    rw [Program.check,ok.site]
    change (p.claim.agrees s && (!p.notNaN || s.constant)) = true
    rw [Claim.agrees,ok.separate,decide_eq_true ok.answer]
    cases test : p.notNaN with
    | false => rfl
    | true => rw [ok.constant test]; rfl
end JsProof.Test262.IntrinsicType

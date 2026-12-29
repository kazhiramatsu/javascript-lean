import Test262AnnexParameterFrame

/-!
A direct lexical assertion runs immediately. A wrapper writes the captured value to an already declared global. Only the fresh mutable case writes f and saves its new value before lexical publication. A conflicting name is read again after the selected block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexParameter
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open ScopeEval (allowed)
open AnnexProperty (permit)

structure Program where
  origin : Origin
  block : Block
  first : Literal
  second : Literal
  deriving Lean.ToExpr

def sample (o : Origin) (name : String) (expected : Literal) (s : State) : Option State := do
  let v ← load o s
  match o.home with
  | .global => assertValue s v expected.value
  | .caller => store name v s

def Sample (o : Origin) (name : String) (expected : Literal) (s t : State) :=
  ∃ v, load o s = some v ∧
    (match o.home with
     | .global => v = expected.value ∧ t = {s with checked := s.checked+1}
     | .caller => Stored name v s t)

theorem sample_iff : sample o name expected s = some t ↔ Sample o name expected s t := by
  constructor
  · intro ok
    obtain ⟨v,read,rest⟩ := unpack ok
    refine ⟨v,read,?_⟩
    cases home : o.home with
    | global => rw [home] at rest;exact asserted_iff.mp rest
    | caller => rw [home] at rest;exact stored_iff.mp rest
  · rintro ⟨v,read,rest⟩
    refine repack read ?_
    cases home : o.home with
    | global => rw [home] at rest;exact asserted_iff.mpr rest
    | caller => rw [home] at rest;exact stored_iff.mpr rest

theorem Sample.direct (h : Sample o name e s t) (script : o.home = .global)
    (read : load o s = some r) : r = e.value ∧ t = {s with checked := s.checked+1} := by
  obtain ⟨_,someV,rest⟩ := h
  cases read.symm.trans someV
  rw [script] at rest
  exact rest

theorem Sample.capture (h : Sample o name e s t) (wrapped : o.home = .caller)
    (read : load o s = some r) : Stored name r s t := by
  obtain ⟨_,someV,rest⟩ := h
  cases read.symm.trans someV
  rw [wrapped] at rest
  exact rest

theorem Sample.preserved (h : Sample o name e s t) (diff : key "f" ≠ key name)
    (had : Cell o.home .f s v) : Cell o.home .f t v := by
  obtain ⟨_,_,rest⟩ := h
  cases home : o.home with
  | global =>
    rw [home] at had rest
    obtain ⟨_,rfl⟩ := rest
    exact had
  | caller =>
    rw [home] at had rest
    exact Stored.cell rest had diff

def between (p : Program) (s : State) : Option State := do
  if AnnexBarrier.eligible p.origin.path .f then
    let .writable n := p.origin | none
    let assigned ← AnnexEval.write .caller .f (num n) s
    let captured ← sample p.origin p.origin.slot p.second assigned
    enterBlock p.origin.home p.origin.path p.block captured
  else
    let u ← enterBlock p.origin.home p.origin.path p.block s
    sample p.origin p.origin.slot p.second u

inductive Interval (p : Program) (s : State) : State → Prop
  | protectedName : ¬Eligible p.origin.path .f →
    Entered p.origin.home p.origin.path p.block s u →
    Sample p.origin p.origin.slot p.second u t → Interval p s t
  | mutableName : p.origin = .writable n →
    AnnexEval.write .caller .f (num n) s = some u →
    Sample p.origin p.origin.slot p.second u v →
    Entered p.origin.home p.origin.path p.block v t → Interval p s t

theorem between_iff : between p s = some t ↔ Interval p s t := by
  constructor
  · intro ok
    rw [between] at ok
    split at ok
    next yes =>
      obtain ⟨n,h⟩ := (allowed_iff _).mp (AnnexBarrier.eligible_iff.mp yes)
      split at ok
      next m eq =>
        obtain ⟨_,written,rest⟩ := unpack ok
        obtain ⟨_,sampled,last⟩ := unpack rest
        exact .mutableName eq written (sample_iff.mp sampled) (enter_iff.mp last)
      next => cases ok
    next no =>
      obtain ⟨_,entered,done⟩ := unpack ok
      exact .protectedName (fun h => no (AnnexBarrier.eligible_iff.mpr h))
        (enter_iff.mp entered) (sample_iff.mp done)
  · intro done
    rw [between]
    cases done with
    | protectedName no entered compared =>
      rw [ite_eq_right (fun h => no (AnnexBarrier.eligible_iff.mp h))]
      exact repack (enter_iff.mpr entered) (sample_iff.mpr compared)
    | mutableName eq written captured entered =>
      have yes := (allowed_iff _).mpr ⟨_,eq⟩
      rw [ite_eq_left (AnnexBarrier.eligible_iff.mpr yes)]
      rw [eq] at captured entered ⊢
      exact repack written (repack (sample_iff.mpr captured) (enter_iff.mpr entered))

end JsProof.Test262.AnnexParameter

import Test262ThrowAliasCheck

/-!
An accepted comparison reads exactly the last write. This follows from ordinary Set/Get determinism, the initialized own descriptor and preservation of the thrown identity. The source check supplies both the execution and this derived value property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowAlias
open GeneratorMeta (unpack repack)

def Stores (h : World) (v : Objects.Value) : Prop :=
  ∃ o, h.node 1 = some o ∧ o.own (field "i") = some (.fresh v)

theorem initial (lit : Literal) : Stores lit.world (num lit.i) := ⟨lit.object,rfl,own_i lit⟩

theorem Put.written {n h t old} (ok : Put n h t) (pre : Stores h old) :
    Stores t (num n) := by
  obtain ⟨o,node,own⟩ := pre
  have eq := Objects.Set.deterministic ok
    (TryFlow.replace_iff.mp (TryFlow.replaced node own invoke (num n)))
  cases eq
  exact ⟨_,Objects.Heap.node_setNode node _,Objects.Object.own_put _ _ _⟩

theorem Handling.written {change h t n} (ok : Handling change h t) (pre : Stores h (num n)) :
    Stores t (num (change.getD n)) := by
  cases ok with
  | empty => exact pre
  | write hit => exact hit.written pre

theorem Row.Proved.last {r : Row} {h t old} (ok : r.Proved h t) (pre : Stores h old) :
    Stores t (num (r.change.getD r.assigned)) ∧
    num r.expected = num (r.change.getD r.assigned) := by
  obtain ⟨u,v,a,b,read⟩ := ok
  have data := b.written (a.written pre)
  obtain ⟨o,node,own⟩ := data
  have eq := read.deterministic (TryFlow.data_read node own invoke)
  obtain ⟨first,rfl⟩ := Prod.mk.inj eq
  exact ⟨⟨o,node,own⟩,Objects.Completion.normal.inj first⟩

inductive RowChecks : List Row → Prop
  | nil : RowChecks []
  | cons : num r.expected = num (r.change.getD r.assigned) →
      RowChecks rs → RowChecks (r :: rs)

theorem Rows.visible {rs h t old} (ok : Rows rs h t) (pre : Stores h old) :
    RowChecks rs := by
  induction ok generalizing old with
  | nil => exact .nil
  | cons one _ ih =>
    obtain ⟨post,eq⟩ := one.last pre
    exact .cons eq (ih post)

structure Program where
  lit : Literal
  claims : Expectations
  first : Row
  rest : List Row
  deriving Lean.ToExpr

def run (p : Program) : Option World := do
  let (_,s) ← TryFlow.catcher 1 (inspect p.claims) p.lit.world
  rows (p.first :: p.rest) s

def Observed (p : Program) : Prop :=
  p.claims.Hold p.lit ∧
  (∃ t, Rows (p.first :: p.rest) p.lit.world t) ∧
  RowChecks (p.first :: p.rest)

def check (p : Program) := (run p).isSome

theorem check_iff : check p = true ↔ Observed p := by
  constructor
  · intro h
    unfold check at h
    cases eq : run p with
    | none => rw [eq] at h;cases h
    | some t =>
      unfold run at eq
      obtain ⟨r,hit,more⟩ := unpack eq
      obtain ⟨yes,rfl⟩ := inspect_iff.mp hit
      have steps := rows_iff.mp more
      exact ⟨yes,⟨t,steps⟩,steps.visible (initial _)⟩
  · rintro ⟨yes,⟨t,steps⟩,_⟩
    have ran : run p = some t := repack (inspect_iff.mpr ⟨yes,rfl⟩) (rows_iff.mpr steps)
    rw [check,ran]
    rfl

end JsProof.Test262.ThrowAlias

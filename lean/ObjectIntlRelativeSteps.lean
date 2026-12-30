import ObjectIntlRelative

/-!
A trace for every successful normalization check, including abrupt
completion at either conversion. The unit conversion receives the heap
produced by ToNumber. A fresh RangeError is allocated only after both
have normally returned.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Relative
open Values (Text Number)

variable {S : Type} {h t k : Heap S} {ops : Strings.Ops S}
  {v u : Value} {p : ObjectId} {n : Number} {x : Text} {out : Outcome S Arguments}

abbrev Numeric (ops : Strings.Ops S) (h : Heap S) (v : Value) :=
  Strings.Coerced ops h v .number ops.codec.asNumber
abbrev UnitText (ops : Strings.Ops S) (h : Heap S) (u : Value) :=
  Strings.Coerced ops h u .string ops.codec.asText

inductive Steps (ops : Strings.Ops S) (p : ObjectId) (h : Heap S) (v u : Value) :
    Outcome S Arguments → Prop where
  | typeNumber : Numeric ops h v (.typeError,t₀) → Steps ops p h v u (.typeError,t₀)
  | abruptNumber : Numeric ops h v (.throwValue e,t₀) → Steps ops p h v u (.throwValue e,t₀)
  | typeUnit : Numeric ops h v (.normal n₀,t₀) → UnitText ops t₀ u (.typeError,k₀) →
      Steps ops p h v u (.typeError,k₀)
  | abruptUnit : Numeric ops h v (.normal n₀,t₀) → UnitText ops t₀ u (.throwValue e,k₀) →
      Steps ops p h v u (.throwValue e,k₀)
  | converted : Numeric ops h v (.normal n₀,t₀) → UnitText ops t₀ u (.normal x₀,k₀) →
      Steps ops p h v u (finish p k₀ n₀ x₀)

theorem Steps.exec (steps : Steps ops p h v u out) : normalize ops p h v u = some out := by
  cases steps with
  | typeNumber a | abruptNumber a =>
    rw [normalize,Strings.toNumber,Strings.coerce_iff.mpr a]
    rfl
  | typeUnit a b | abruptUnit a b | converted a b =>
    rw [normalize,Strings.toNumber,Strings.coerce_iff.mpr a]
    dsimp only [Bind.bind,Option.bind,Outcome.bind]
    rw [Strings.toText,Strings.coerce_iff.mpr b]

theorem steps_iff : normalize ops p h v u = some out ↔ Steps ops p h v u out := by
  refine ⟨?_,Steps.exec⟩
  intro ok
  rw [normalize] at ok
  cases a : Strings.toNumber ops h v with
  | none => rw [a] at ok; cases ok
  | some step =>
    rw [a] at ok
    have left := Strings.coerce_iff.mp a
    rcases step with ⟨r,t⟩
    cases r with
    | typeError => cases ok; exact .typeNumber left
    | throwValue => cases ok; exact .abruptNumber left
    | normal n =>
      dsimp only [Bind.bind,Option.bind,Outcome.bind] at ok
      cases b : Strings.toText ops t u with
      | none => rw [b] at ok; cases ok
      | some step =>
        rw [b] at ok
        have right := Strings.coerce_iff.mp b
        rcases step with ⟨r,k⟩
        cases r with
        | typeError => cases ok; exact .typeUnit left right
        | throwValue => cases ok; exact .abruptUnit left right
        | normal => cases ok; exact .converted left right

theorem range_iff : finish p h n x = raise p h ↔
    n.isFinite = false ∨ (n.isFinite = true ∧ singular x = none) := by
  rw [finish]
  cases e : n.isFinite with
  | false => exact ⟨fun _ => Or.inl rfl,fun _ => rfl⟩
  | true =>
    cases s : singular x with
    | none => exact ⟨fun _ => Or.inr ⟨rfl,rfl⟩,fun _ => rfl⟩
    | some a =>
      constructor
      · intro ok; cases ok
      · rintro (bad|⟨_,bad⟩) <;> cases bad

theorem fresh_error (p : ObjectId) (h : Heap S) :
    h.node h.nodes.length = none ∧
    (raise p h).2.node h.nodes.length = some {prototype := some p} :=
  ⟨Heap.allocate_fresh h {prototype := some p},Heap.node_allocate h _⟩

theorem nonfinite_symbol {r : Number} (a : Numeric ops h v (.normal r,t))
    (b : UnitText ops t u (.typeError,k)) :
    normalize ops p h v u = some (.typeError,k) :=
  Steps.exec (.typeUnit a b)

end JsProof.Objects.Intl.Relative

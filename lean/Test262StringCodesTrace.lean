import Test262StringCodesNumeric
import ObjectStringConversion

/-! Left-to-right Number conversion after the argument list has been
evaluated. The first abrupt completion keeps its own heap. The
representability guard excludes impossible strings from successful runs. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCodes
open Objects Values

inductive Result where
  | text (s : Text) | rangeError | typeError | thrown (v : Objects.Value)

variable {S : Type}

def walk (ops : Strings.Ops S) (m : Method) (h : Heap S) (acc : Text) :
    List Objects.Value → Option (Result × Heap S)
  | [] => if Strings.allowed acc then some (.text acc,h) else none
  | v :: vs => do
    let (c,t) ← Strings.toNumber ops h v
    match c with
    | .typeError => return (.typeError,t)
    | .throwValue e => return (.thrown e,t)
    | .normal n =>
      match fragment m n with
      | none => return (.rangeError,t)
      | some piece => walk ops m t (acc ++ piece) vs

abbrev Converted (ops : Strings.Ops S) (h : Heap S) (v : Objects.Value) :=
  Strings.Coerced ops h v .number ops.codec.asNumber

inductive Walk (ops : Strings.Ops S) (m : Method) :
    Heap S → Text → List Objects.Value → Result × Heap S → Prop where
  | done (valid : Text.Representable acc) : Walk ops m h acc [] (.text acc,h)
  | invalid (failed : Converted ops h v (.typeError,t)) :
      Walk ops m h acc (v :: vs) (.typeError,t)
  | thrown (failed : Converted ops h v (.throwValue e,t)) :
      Walk ops m h acc (v :: vs) (.thrown e,t)
  | range (got : Converted ops h v (.normal n,t))
      (points : m = .points)
      (bad : ¬ ∃ cp, NumberOps.Exact (.number n) (.ofNat cp) ∧ cp < 0x110000) :
      Walk ops m h acc (v :: vs) (.rangeError,t)
  | more (got : Converted ops h v (.normal n,t))
      (made : Fragment n m piece) (rest : Walk ops m t (acc ++ piece) vs out) :
      Walk ops m h acc (v :: vs) out

variable {ops : Strings.Ops S} {m : Method} {h t : Heap S}
  {acc : Text} {vs : List Objects.Value} {v : Objects.Value} {out : Result × Heap S}

theorem walk_iff : walk ops m h acc vs = some out ↔ Walk ops m h acc vs out := by
  constructor
  · induction vs generalizing h acc with
    | nil =>
      rw [walk]
      split
      next ok => intro eq; cases eq; exact .done (Strings.allowed_iff.mp ok)
      next => intro eq; cases eq
    | cons v vs ih =>
      intro ok
      rw [walk] at ok
      obtain ⟨⟨c,t⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
      have got := Strings.coerce_iff.mp ran
      cases c with
      | typeError => cases rest; exact .invalid got
      | throwValue => cases rest; exact .thrown got
      | normal n =>
        dsimp only at rest
        cases made : fragment m n with
        | none =>
          rw [made] at rest
          cases rest
          exact .range got (rejected_iff.mp made).1 (rejected_iff.mp made).2
        | some piece =>
          rw [made] at rest
          exact .more got (fragment_iff.mp made) (ih rest)
  · intro run
    induction run with
    | done valid => rw [walk,ite_eq_left (Strings.allowed_iff.mpr valid)]
    | invalid failed | thrown failed =>
      rw [walk,Strings.toNumber,Strings.coerce_iff.mpr failed]
      rfl
    | range got points bad =>
      rw [walk,Strings.toNumber,Strings.coerce_iff.mpr got]
      dsimp only [Bind.bind,Option.bind]
      rw [rejected_iff.mpr ⟨points,bad⟩]
      rfl
    | more got made _ ih =>
      rw [walk,Strings.toNumber,Strings.coerce_iff.mpr got]
      dsimp only [Bind.bind,Option.bind]
      rw [fragment_iff.mpr made]
      exact ih

theorem Walk.deterministic (a : Walk ops m h acc vs out)
    (b : Walk ops m h acc vs other) : out = other :=
  Option.some.inj ((walk_iff.mpr a).symm.trans (walk_iff.mpr b))

theorem Walk.abrupt {r : Result} {tail : List Objects.Value}
    (a : Walk ops m h acc vs (r,t)) (bad : ∀ s, r ≠ .text s) :
    Walk ops m h acc (vs ++ tail) (r,t) := by
  generalize eq : (r,t) = out at a
  induction a with
  | done valid => cases eq; exact False.elim (bad _ rfl)
  | invalid failed => exact .invalid failed
  | thrown failed => exact .thrown failed
  | range got points err => exact .range got points err
  | more got made _ ih => exact .more got made (ih eq)

theorem Walk.success {s : Text} (a : Walk ops m h acc vs (.text s,t)) :
    Text.Representable s := by
  generalize eq : (Result.text s,t) = out at a
  induction a with
  | done valid => cases eq; exact valid
  | invalid | thrown | range => cases eq
  | more _ _ _ ih => exact ih eq

end JsProof.Test262.StringCodes

import ObjectIntlEndpoints

/-!
An independent derivation records the heap after each conversion and
the throw site. A throwing second conversion wins even if the first
converted value would itself have failed the final range check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Endpoints
variable {S : Type}

inductive Steps (m : Method) (ops : Strings.Ops S) (p : ObjectId) (h : Heap S)
    (a b : Value) : Outcome S Pair → Prop where
  | missing : (a = Value.undef ∨ b = Value.undef) → Steps m ops p h a b (.typeError,h)
  | leftType : missing a b = false → Converted m ops h a (.typeError,t) →
      Steps m ops p h a b (.typeError,t)
  | leftThrow : missing a b = false → Converted m ops h a (.throwValue e,t) →
      Steps m ops p h a b (.throwValue e,t)
  | rightType : missing a b = false → Converted m ops h a (.normal x,t) →
      Converted m ops t b (.typeError,u) → Steps m ops p h a b (.typeError,u)
  | rightThrow : missing a b = false → Converted m ops h a (.normal x,t) →
      Converted m ops t b (.throwValue e,u) → Steps m ops p h a b (.throwValue e,u)
  | values : missing a b = false → Converted m ops h a (.normal x,t) →
      Converted m ops t b (.normal y,u) → Steps m ops p h a b (finish p x y u)

variable {m : Method} {ops : Strings.Ops S} {p : ObjectId} {h t u : Heap S}
  {a b : Value} {out : Outcome S Pair}

theorem Steps.exec (s : Steps m ops p h a b out) :
    normalize m ops p h a b = some out := by
  cases s with
  | missing one => exact undefined_first one _ _ _ _
  | leftType active got | leftThrow active got =>
    rw [normalize,active,convert,Strings.coerce_iff.mpr got]; rfl
  | rightType active got bad | rightThrow active got bad | values active got bad =>
    rw [normalize,active,convert,Strings.coerce_iff.mpr got]
    simp only [Bool.false_eq_true,ite_false,Outcome.after,Option.bind_some,Outcome.bind]
    rw [convert,Strings.coerce_iff.mpr bad]; rfl

theorem steps_iff : normalize m ops p h a b = some out ↔ Steps m ops p h a b out := by
  refine ⟨?_,Steps.exec⟩
  intro done
  rw [normalize] at done
  cases active : missing a b with
  | true =>
    rw [active] at done
    cases done
    exact .missing (of_decide_eq_true active)
  | false =>
    rw [active] at done
    cases left : convert m ops h a with
    | none => rw [left] at done; cases done
    | some first =>
      obtain ⟨x,t⟩ := first
      rw [left] at done
      have a1 := Strings.coerce_iff.mp left
      cases x with
      | typeError => cases done; exact .leftType active a1
      | throwValue => cases done; exact .leftThrow active a1
      | normal x =>
        change Outcome.after (convert m ops t b) _ = some out at done
        cases right : convert m ops t b with
        | none => rw [right] at done; cases done
        | some second =>
          obtain ⟨y,u⟩ := second
          rw [right] at done
          have b1 := Strings.coerce_iff.mp right
          cases y with
          | typeError => cases done; exact .rightType active a1 b1
          | throwValue => cases done; exact .rightThrow active a1 b1
          | normal y => cases done; exact .values active a1 b1

theorem unique {out'} (first : Steps m ops p h a b out) (other : Steps m ops p h a b out') :
    out = out' := Option.some.inj (first.exec.symm.trans other.exec)

theorem ready_iff {slots : Slots} {i : ObjectId}
    (branded : slots i m.service.name = true) {args} :
    run m slots ops p h (.object i) args = some out ↔
      Steps m ops p h (pair args).1 (pair args).2 out := by
  rw [run,Intl.accepts branded]
  exact steps_iff

theorem right_precedes {x : Measure} {e}
    (active : missing a b = false)
    (left : Converted m ops h a (.normal x,t))
    (right : Converted m ops t b (.throwValue e,u)) :
    ∀ p, normalize m ops p h a b = some (.throwValue e,u) :=
  fun _ => Steps.exec (.rightThrow active left right)

end JsProof.Objects.Intl.Endpoints

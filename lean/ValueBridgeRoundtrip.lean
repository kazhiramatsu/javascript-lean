import ValueBridge

/- Exact round trips on the shared ASTs. The M1 environment discharges
   each variable lookup. Source positions and names survive unchanged. -/
set_option backward.match.sparseCases false

namespace JsProof.Values.Bridge

private def two (op : Logical) : Option (Tree Named) → Option (Tree Named) →
    Option (Tree Named)
  | some a, some b => some (.bin op a b)
  | _, _ => none

private def three : Option (Tree Named) → Option (Tree Named) → Option (Tree Named) →
    Option (Tree Named)
  | some c, some a, some b => some (.cond c a b)
  | _, _, _ => none

def raiseTree (ρ : Env) : Expr → Option (Tree Named)
  | .lit v => some (.leaf (.inl v))
  | .var name pos => (ρ.lookup name).map fun _ => .leaf (.inr (name, pos))
  | .bin .andOp l r => two .andOp (raiseTree ρ l) (raiseTree ρ r)
  | .bin .orOp l r => two .orOp (raiseTree ρ l) (raiseTree ρ r)
  | .cond c l r => three (raiseTree ρ c) (raiseTree ρ l) (raiseTree ρ r)
  | _ => none

variable {ρ : Env} {e : Expr} {t : Tree Named}

private theorem parts_two {op : Logical} {a b : Option (Tree Named)}
    (h : two op a b = some t) :
    ∃ l r, a = some l ∧ b = some r ∧ t = .bin op l r := by
  cases a <;> cases b <;> cases h
  exact ⟨_, _, rfl, rfl, rfl⟩

private theorem parts_three {q a b : Option (Tree Named)} (h : three q a b = some t) :
    ∃ c l r, q = some c ∧ a = some l ∧ b = some r ∧ t = .cond c l r := by
  cases q <;> cases a <;> cases b <;> cases h
  exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

theorem raise_lower {ρ : Env} {e : Expr} {t : Tree Named} (h : raiseTree ρ e = some t) : lower (namedExpr ρ) t = some e := by
  cases e with
  | lit v => cases h; rfl
  | var name pos =>
    rw [raiseTree] at h
    cases found : ρ.lookup name with
    | none => rw [found] at h; cases h
    | some v =>
      rw [found] at h
      cases h
      rw [lower, namedExpr, found]
      rfl
  | bin op l r =>
    cases op with
    | andOp | orOp =>
      rw [raiseTree] at h
      obtain ⟨a, b, left, right, rfl⟩ := parts_two h
      have hl := raise_lower left
      have hr := raise_lower right
      rw [lower, hl, hr]
      rfl
    | _ => cases h
  | cond c l r =>
    rw [raiseTree] at h
    obtain ⟨q, a, b, test, left, right, rfl⟩ := parts_three h
    have ht := raise_lower test
    have hl := raise_lower left
    have hr := raise_lower right
    rw [lower, ht, hl, hr]
    rfl
  | _ => cases h
termination_by structural e

theorem lower_raise (h : lower (namedExpr ρ) t = some e) : raiseTree ρ e = some t := by
  induction t generalizing e with
  | leaf atom =>
    cases atom with
    | inl v => cases h; rfl
    | inr binding =>
      obtain ⟨name, pos⟩ := binding
      rw [lower, namedExpr] at h
      cases found : ρ.lookup name with
      | none => rw [found] at h; cases h
      | some v =>
        rw [found] at h
        cases h
        rw [raiseTree, found]
        rfl
  | neg => cases h
  | bin op a b left right =>
    cases op with
    | coalesce => cases h
    | andOp | orOp =>
      rw [lower] at h
      cases l : lower (namedExpr ρ) a <;> cases r : lower (namedExpr ρ) b <;>
        rw [l, r] at h <;> cases h
      rw [raiseTree, left l, right r]
      rfl
  | cond c a b test left right =>
    rw [lower] at h
    cases q : lower (namedExpr ρ) c <;> cases l : lower (namedExpr ρ) a <;>
      cases r : lower (namedExpr ρ) b <;> rw [q, l, r] at h <;> cases h
    rw [raiseTree, test q, left l, right r]
    rfl

theorem roundtrip : raiseTree ρ e = some t ↔ lower (namedExpr ρ) t = some e :=
  ⟨raise_lower, lower_raise⟩

theorem raise_exec {p : Program} {tr : History} {v : Value}
    (h : raiseTree ρ e = some t) (missing : String → Nat → Output Value) :
    JsProof.Exec p (.eval ρ e [] tr) (.ret v) tr ↔
      Exec (namedInterpreter ρ missing) t (observe v) :=
  iff_exec (named_shared (raise_lower h) missing)

theorem raise_budget (h : raiseTree ρ e = some t) (missing : String → Nat → Output Value)
    (p : Program) (tr : History) (n : Nat) :
    Agreement tr (JsProof.run p n (.eval ρ e [] tr))
      (drive (namedInterpreter ρ missing) n (.visit t [])) :=
  same_budget (.visit (named_shared (raise_lower h) missing) .nil) p n

end JsProof.Values.Bridge

import ObjectBufferMoveViews

/-!
Shared transport for FromHex and FromBase64. ECMA-262 (2026) §23.3.3.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Uint8Text
open JsProof.Values

/-- ECMAScript strings and buffers store distinct units. A result counts
UTF-16 code units and emits a list of unsigned octets. -/
structure Decoded where
  read : Nat
  bytes : List Nat
  syntaxError : Bool
  deriving DecidableEq, Repr, Lean.ToExpr

def Octets (xs : List Nat) := ∀ x ∈ xs, x < 256

def Decoded.written (r : Decoded) := r.bytes.length

structure Bounded (n cap : Nat) (r : Decoded) : Prop where
  chars : r.read ≤ n
  writes : r.written ≤ cap
  octets : Octets r.bytes

/-- Reporting the syntax error happens after copying the decoded prefix. -/
structure Report where
  read : Nat
  written : Nat
  deriving DecidableEq, Repr, Lean.ToExpr

def Decoded.answer (r : Decoded) : Option Report :=
  if r.syntaxError then none else some ⟨r.read,r.written⟩

variable {r : Decoded}

theorem Decoded.error_iff : r.answer = none ↔ r.syntaxError = true := by
  rw [answer]
  cases r.syntaxError <;> simp

theorem Decoded.normal_iff :
    r.answer = some v ↔ r.syntaxError = false ∧ v = ⟨r.read,r.written⟩ := by
  rw [answer]
  cases r.syntaxError <;> simp [eq_comm]

theorem octets_cons : Octets (x::xs) ↔ x < 256 ∧ Octets xs := by
  constructor
  · intro ok
    exact ⟨ok x (.head _),fun y mem => ok y (.tail _ mem)⟩
  · rintro ⟨one,tail⟩ y mem
    cases mem with
    | head => exact one
    | tail _ later => exact tail y later

theorem octets_append : Octets (xs ++ ys) ↔ Octets xs ∧ Octets ys := by
  constructor
  · intro ok
    exact ⟨fun x h => ok x (List.mem_append_left _ h),
      fun y h => ok y (List.mem_append_right _ h)⟩
  · rintro ⟨a,b⟩ x mem
    exact (List.mem_append.mp mem).elim (a _) (b _)

theorem octets_iff (xs : List Nat) : xs.all (fun x => decide (x < 256)) = true ↔ Octets xs := by
  induction xs with
  | nil => exact ⟨(fun _ _ h => nomatch h), fun _ => rfl⟩
  | cons a xs ih => rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq,ih,octets_cons]

end JsProof.Objects.Uint8Text

import Test262Uint8StoreSuite
import ObjectUint8HexOrder

/-!
Hex method execution on fresh ordinary Uint8Arrays. The set operation writes decoded bytes even when the method reports a SyntaxError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Hex
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store

inductive Request where
  | fromHex (input : Text)
  | setFromHex (target : Target) (input : Text)
  | toHex (target : Target)
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Program := Suite Request

def run : Request → Option Output
  | .fromHex s => if s.length < 2^53 then some (create (Hex.decode s)) else none
  | .setFromHex b s =>
    if s.length < 2^53 ∧ ready b = true then
      some (commit b (Hex.decode s b.view.length))
    else none
  | .toHex b =>
    if ready b = true ∧ 2*b.view.length < 2^53 then some (.string (Hex.encode b.view)) else none

inductive Called : Request → Output → Prop where
  | factory : s.length < 2^53 → Hex.Decodes s (2^53-1) r → Created r out →
      Called (.fromHex s) out
  | store {b : Target} : s.length < 2^53 → Hex.Decodes s b.view.length r →
      Committed b r out → Called (.setFromHex b s) out
  | encode {b : Target} : Ready b → Viewed b → 2*b.view.length < 2^53 →
      Called (.toHex b) (.string (Hex.encode b.view))

theorem call_iff : run q = some out ↔ Called q out := by
  constructor
  · intro ok
    cases q with
    | fromHex s =>
      rw [run] at ok
      split at ok
      next small =>
        cases ok
        have decoded := (Hex.decode_iff (s := s) (n := 2^53-1)).mp rfl
        exact .factory small decoded ((create_iff decoded.bounds.1).mp rfl)
      · cases ok
    | setFromHex b s =>
      rw [run] at ok
      split at ok
      next ready =>
        cases ok
        have decoded := (Hex.decode_iff (s := s) (n := b.view.length)).mp rfl
        exact .store ready.1 decoded ((commit_iff decoded.bounds.1).mp ⟨ready.2,rfl⟩)
      · cases ok
    | toHex b =>
      rw [run] at ok
      split at ok
      next safe =>
        cases ok
        have ok := ready_iff.mp safe.1
        exact .encode ok ok.viewed safe.2
      · cases ok
  · intro ok
    cases ok with
    | factory small decoded alloc =>
      rw [run,ite_eq_left small,Hex.decode_iff.mpr decoded,(create_iff decoded.bounds.1).mpr alloc]
    | store small decoded store =>
      obtain ⟨safe,written⟩ := (commit_iff decoded.bounds.1).mpr store
      rw [run,ite_eq_left (And.intro small safe),Hex.decode_iff.mpr decoded,written]
    | encode safe _ fits =>
      rw [run,ite_eq_left (And.intro (ready_iff.mpr safe) fits)]

theorem Called.unique (first : Called q a) (second : Called q b) : a = b :=
  Option.some.inj ((call_iff.mpr first).symm.trans (call_iff.mpr second))

theorem abrupt_state (run : Called (.setFromHex b s) (.syntax (some after))) :
    ∃ r, Hex.Decodes s b.view.length r ∧ r.syntaxError = true ∧
      after = b.put r.bytes ∧ ∀ id, ∃ h t, Copied b r id h t := by
  cases run with
  | store _ decode state => exact ⟨_,decode,state.abrupt⟩

theorem odd_writes_nothing (ok : Ready b) (small : s.length < 2^53)
    (odd : s.length % 2 ≠ 0) : Called (.setFromHex b s) (.syntax (some b)) := by
  obtain ⟨before,view,after⟩ := b
  apply call_iff.mp
  rw [run,ite_eq_left (And.intro small (ready_iff.mpr ok)),Hex.odd_length _ _ odd]
  rfl

def approved (array : Bool) (p : Program) :=
  (helper p == array) && !p.isEmpty && passed run p

def Runs (array : Bool) (p : Program) :=
  helper p = array ∧ p.isEmpty = false ∧ Executed Called p

theorem approved_iff {array p} : approved array p = true ↔ Runs array p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    passed_iff call_iff,Runs,and_assoc]

end JsProof.Test262.Uint8Hex

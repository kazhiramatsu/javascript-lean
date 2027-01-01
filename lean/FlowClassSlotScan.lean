import FlowClassSlotEnter
import Test262ArgumentContext

/-! Each emitted token consumes a nonempty prefix. Scanning the
    direct-eval argument with its code-unit length supplies enough fuel
    for any derivation of the existing lexical judgment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ArgumentContexts.ContextFlow
open Objects DescriptorScripts
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open ArgumentScripts.MapFlow (Code)

open Negative.Targets

def scanCode : Nat → List Char → Code (List T)
  | _,[] => .done []
  | 0,_::_ => .blocked "eval scan exhausted"
  | n+1,c::cs =>
    fetch (token c cs) fun piece =>
    (scanCode n piece.2.rest).bind fun rest => .done (piece.1::rest)

theorem scan_effect (n cs h) : Reads h (scanCode n cs) (Negative.Targets.scan n cs) := by
  induction n generalizing cs with
  | zero => cases cs <;> rfl
  | succ n ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [scanCode,Negative.Targets.scan]
      cases token c cs with
      | none => rfl
      | some piece =>
        rcases piece with ⟨k,tail⟩
        rw [Reads,Flow.Linear.lookup]
        have seen := ih tail.rest
        unfold Reads at seen
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [sequence,seen]
        cases Negative.Targets.scan n tail.rest <;> rfl

theorem sufficient {cs ts n} (scanned : Negative.Targets.Scanned cs ts)
    (bound : cs.length ≤ n) : Negative.Targets.scan n cs = some ts := by
  induction scanned generalizing n with
  | done => cases n <;> rfl
  | @emit c cs k tail ts hit next ih =>
    cases n with
    | zero => cases bound
    | succ n =>
      have size : tail.rest.length ≤ cs.length := by
        obtain ⟨front,eq⟩ := tail.suffix.witness
        exact Nat.le_trans (Nat.le_add_left _ _)
          (Nat.le_of_eq ((List.length_append (as := front) (bs := tail.rest)).symm.trans
            (congrArg List.length eq.symm)))
      rw [Negative.Targets.scan,hit]
      change (Negative.Targets.scan n tail.rest).map (k :: ·) = _
      rw [ih (Nat.le_trans size (Nat.le_of_succ_le_succ bound))]; rfl

theorem scanned_iff {p : Direct} {ts h t} :
    Runs machine (scanCode p.code.length p.inner) h ts t ↔
    Negative.Targets.Scanned p.inner ts ∧ h = t := by
  rw [Flow.Linear.returning (scan_effect ..)]
  constructor
  · exact fun h => ⟨scan_sound h.1,h.2⟩
  · exact fun h => ⟨sufficient h.1 (Nat.le_of_eq (List.length_map ..)),h.2⟩

end JsProof.Test262.ArgumentContexts.ContextFlow

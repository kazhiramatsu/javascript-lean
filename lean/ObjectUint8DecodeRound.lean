import ObjectUint8DecodeRun

/-!
Every byte string encoded with padding is a complete input for all three tail policies. Without padding, the loose decoder suffices, at any adequate destination capacity. The proof includes the exact read count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4136

namespace JsProof.Objects.Uint8Text.Base64
open JsProof.Values

variable {url omitPad : Bool} {mode : Tail}
  {cap i j k l a b c d seen : Nat} {s : Text} {r : Decoded}

theorem ordinary (ok : digit url i = some n) : space i = false := by
  rw [space,decide_eq_false_iff_not]
  rintro (rfl|rfl|rfl|rfl|rfl) <;> cases url <;> cases ok

theorem digit_step (ok : digit url i = some n) (p : Pending) (cap : Nat) :
    advance url cap p i = accept cap n p := by
  have eq : i ≠ 61 := by rintro rfl; cases url <;> cases ok
  rw [advance,ordinary ok,ite_eq_right (by decide : ¬false = true),ite_eq_right eq,ok]

theorem third_step (ok : digit url k = some c) (a b cap : Nat) :
    advance url (cap+2) (.two a b) k = .next (.three a b c) := by
  rw [digit_step ok,accept,ite_eq_right (Nat.succ_ne_succ_iff.mpr (Nat.succ_ne_zero _))]

theorem fourth_step (ok : digit url l = some d) (a b c cap : Nat) :
    advance url (cap+3) (.three a b c) l = .emit (high a b) (middle b c) (low c d) := by
  rw [digit_step ok,accept,ite_eq_right
    (Nat.succ_ne_succ_iff.mpr (Nat.succ_ne_succ_iff.mpr (Nat.succ_ne_zero _)))]

theorem two_steps (room : cap ≠ 0) (left : digit url i = some a) (right : digit url j = some b)
    (rest : Runs url mode cap 2 (.two a b) s r) :
    Decodes url mode (i::j::s) cap r :=
  Runs.next room (digit_step left .start cap)
    (.next room (digit_step right (.one a) cap) rest)

theorem full_steps (p : digit url i = some a) (q : digit url j = some b)
    (v : digit url k = some c) (w : digit url l = some d)
    (rest : Decodes url mode s cap r) :
    Decodes url mode (i::j::k::l::s) (cap+3)
      (commit 4 (high a b) (middle b c) (low c d) r) := by
  apply two_steps (Nat.succ_ne_zero _) p q
  refine .next (Nat.succ_ne_zero _) (third_step v a b (cap+1)) ?_
  refine .emit (Nat.succ_ne_zero _) (fourth_step w a b c cap) ?_
  change Runs url mode (cap+3-3) 0 .start s r
  rw [Nat.add_sub_cancel]
  exact rest

theorem padded_steps2 (room : cap ≠ 0) (zero : b % 16 = 0)
    (can : omitPad = false ∨ mode = .loose) :
    Runs url mode cap 2 (.two a b) (pad omitPad 2)
      ⟨2 + (pad omitPad 2).length,[high a b],false⟩ := by
  cases omitPad with
  | false =>
    refine .next room rfl (.next room rfl ?_)
    have done := Runs.eof (url := url) (mode := mode) (seen := 4) (p := .padded2 a b) room
    rw [finish,ite_eq_right (fun bad => bad.2 zero)] at done
    exact done
  | true =>
    have eq := can.resolve_left (by decide)
    subst mode
    exact .eof room

theorem padded_steps3 (room : cap ≠ 0) (zero : c % 4 = 0)
    (can : omitPad = false ∨ mode = .loose) :
    Runs url mode cap 3 (.three a b c) (pad omitPad 1)
      ⟨3 + (pad omitPad 1).length,[high a b,middle b c],false⟩ := by
  cases omitPad with
  | false =>
    refine .next room rfl ?_
    have done := Runs.eof (url := url) (mode := mode) (seen := 4) (p := .padded3 a b c) room
    rw [finish,ite_eq_right (fun bad => bad.2 zero)] at done
    exact done
  | true =>
    have eq := can.resolve_left (by decide)
    subst mode
    exact .eof room

theorem Encodes.decodes (ok : Encodes url omitPad xs s)
    (can : omitPad = false ∨ mode = .loose) (extra : Nat) :
    Decodes url mode s (extra + xs.length) ⟨s.length,xs,false⟩ := by
  induction ok with
  | empty =>
    cases extra with
    | zero => exact Runs.full
    | succ n => exact Runs.eof (Nat.succ_ne_zero n)
  | one p q zero =>
    apply two_steps (Nat.succ_ne_zero _) p q
    rw [List.length_cons,List.length_cons]
    rw [show ∀ n, n+1+1 = 2+n from fun n => Nat.add_comm n 2]
    exact padded_steps2 (Nat.succ_ne_zero _) zero can
  | two p q v zero =>
    apply two_steps (Nat.succ_ne_zero _) p q
    refine .next (Nat.succ_ne_zero _) (third_step v _ _ extra) ?_
    simp only [List.length_cons]
    rw [Nat.add_comm (List.length (pad omitPad 1)) 3]
    exact padded_steps3 (Nat.succ_ne_zero _) zero can
  | full p q v w _ ih =>
    have all := full_steps p q v w ih
    rw [commit,Nat.add_comm 4] at all
    exact all

theorem roundtrip (ok : Octets xs) (can : omitPad = false ∨ mode = .loose) (room : xs.length ≤ cap) :
    decode url mode (encode url omitPad xs) cap =
      ⟨(encode url omitPad xs).length,xs,false⟩ := by
  have done := (encoded (url := url) (omitPad := omitPad) ok).decodes can (cap-xs.length)
  rw [Nat.sub_add_cancel room] at done
  exact decode_iff.mpr done

end JsProof.Objects.Uint8Text.Base64

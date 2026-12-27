import ObjectStringConversion

/-! Direct eval on a closed Script consisting solely of one String
literal. The evaluated source is an ECMAScript string, not the outer
literal's raw bytes. An ASCII round trip is checked before reading
the inner literal. Unicode escapes inside both literals are allowed.
The host's permission to compile strings is an explicit parameter. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.LiteralEval
open Values (Text)

def single (source : Text) : Option Text := do
  let program := source.map Char.ofNat
  if Objects.Strings.allowed source = true ∧ program.map Char.toNat = source ∧
      program.all (fun c => decide (c.toNat < 128)) = true then
    let q :: cs := program | none
    let (s,[]) ← Text.quoted q cs | none
    return s
  else none

def Literal (source value : Text) :=
  Text.Representable source ∧ Text.Representable value ∧
    ∃ q cs, (q :: cs).map Char.toNat = source ∧
      (q :: cs).all (fun c => decide (c.toNat < 128)) = true ∧
      (q = '\'' ∨ q = '"') ∧ Text.Characters q cs value []

theorem literal (ok : single source = some value) : Literal source value := by
  unfold single at ok
  dsimp only at ok
  split at ok
  next good =>
    obtain ⟨allowed,roundtrip,ascii⟩ := good
    have valid := Objects.Strings.allowed_iff.mp allowed
    cases eq : source.map Char.ofNat with
    | nil => rw [eq] at ok;cases ok
    | cons q cs =>
      rw [eq] at ok roundtrip ascii
      obtain ⟨pair,read,done⟩ := Objects.Assign.bind_some_iff.mp ok
      split at done
      next =>
        cases done
        have size := valid.2
        rw [← roundtrip,List.length_map,List.length_cons] at size
        exact ⟨valid,Text.quoted_representable read (Nat.le_trans (Nat.le_succ _) size),
          q,cs,roundtrip,ascii,Text.quoted_iff.mp read⟩
      next => cases done
  next => cases ok

def evaluate (allow : Text → Bool) (source : Text) :=
  if allow source then single source else none

theorem evaluated {allow : Text → Bool} (hit : evaluate allow source = some value) :
    allow source = true ∧ Literal source value := by
  unfold evaluate at hit
  split at hit
  next yes => exact ⟨yes,literal hit⟩
  next => cases hit

theorem refused {allow : Text → Bool} (no : allow source = false) :
    evaluate allow source = none := by rw [evaluate,no];rfl

end JsProof.Test262.LiteralEval

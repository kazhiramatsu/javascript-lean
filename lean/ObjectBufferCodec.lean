import ObjectBufferRound

/-! Conversion between unshared byte spans and JS numbers. NaN writes
carry an explicit flag because an implementation can use another NaN
encoding. A matching float read can always recover the NaN value. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.DataViews
open Values

def Format.decode (f : Format) (raw : Nat) : Value :=
  match f with
  | .float16 => .primitive (.number (SmallFloat.half.decode raw))
  | .float32 => .primitive (.number (SmallFloat.single.decode raw))
  | .float64 => .primitive (.number (Number.ofBits (UInt64.ofNat raw)))
  | f => f.fromWord raw

def Format.encodeFloat (f : Format) (n : Number) : Nat :=
  match f with
  | .float16 => SmallFloat.half.encode n
  | .float32 => SmallFloat.single.encode n
  | _ => n.bits.toNat

def Format.encode (f : Format) (x : Value) : Option (Nat × Bool) := do
  if f.floating then
    let .primitive (.number n) := x | none
    return (f.encodeFloat n,n.isNaN)
  return (residue f.width (← f.input x),false)

theorem SmallFloat.encoded_bound (p : SmallFloat) (n : Number) :
    p.encode n < p.sign+p.sign := by
  cases n with
  | nan => cases p <;> decide
  | signed negative m =>
    have small : p.narrow m.val < p.sign := Nat.lt_of_le_of_lt (p.narrow_bound m.val)
      (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
    cases negative with
    | false => exact Nat.lt_of_lt_of_le small (Nat.le_add_left _ _)
    | true => exact Nat.add_lt_add_left small _

theorem Format.float_bound {f : Format} (yes : f.floating = true) (n : Number) :
    f.encodeFloat n < 256^f.width := by
  cases f with
  | float16 => exact SmallFloat.half.encoded_bound n
  | float32 => exact SmallFloat.single.encoded_bound n
  | float64 => exact n.bits.toNat_lt_size
  | _ => cases yes

theorem Format.float_nan {f : Format} (yes : f.floating = true) :
    f.decode (f.encodeFloat .nan) = .primitive (.number .nan) := by
  cases f <;> first | rfl | cases yes

theorem Format.binary64 (n : Number) :
    Format.float64.decode (Format.float64.encodeFloat n) = .primitive (.number n) := by
  change Value.primitive (.number (Number.ofBits (UInt64.ofNat n.bits.toNat))) = _
  rw [UInt64.ofNat_toNat,Number.ofBits_bits]

theorem Format.encoded {f : Format} {v : Value} {raw : Nat} {variableNaN : Bool}
    (yes : f.encode v = some (raw,variableNaN)) :
    raw < 256^f.width ∧ (variableNaN = true → f.decode raw = .primitive (.number .nan)) := by
  unfold Format.encode at yes
  cases mode : f.floating with
  | true =>
    rw [mode] at yes
    cases v with
    | primitive d =>
      cases d with
      | number n =>
        cases yes
        refine ⟨f.float_bound mode n,fun nan => ?_⟩
        cases (Number.isNaN_iff n).mp nan
        exact f.float_nan mode
      | _ => cases yes
    | _ => cases yes
  | false =>
    rw [mode] at yes
    cases input : f.input v with
    | none => rw [input] at yes;cases yes
    | some z =>
      rw [input] at yes
      cases yes
      exact ⟨residue_bound ..,fun bad => by cases bad⟩

theorem Format.decode_integral {f : Format} (whole : f.floating = false) (n : Nat) :
    f.decode n = f.fromWord n := by cases f <;> first | rfl | cases whole

structure Update where
  span : Span
  format : Format
  word : Nat
  variableNaN : Bool
  deriving Repr, Lean.ToExpr

def Access.update (a : Access) : Option Update := do
  guard (a.op.write)
  let v ← a.payload
  let (word,variableNaN) ← a.op.format.encode v
  return ⟨a.span,a.op.format,word,variableNaN⟩

def Update.Valid (w : Update) : Prop :=
  w.span.width = w.format.width ∧ w.word < 256^w.span.width ∧
  (w.variableNaN = true → w.format.decode w.word = .primitive (.number .nan))

theorem Access.updated {a : Access} {w : Update} (ok : a.update = some w) :
    a.op.write = true ∧ w.span = a.span ∧ w.format = a.op.format ∧ w.Valid ∧
    ∃ v, a.payload = some v ∧ a.op.format.encode v = some (w.word,w.variableNaN) := by
  rw [Access.update] at ok
  cases write : a.op.write with
  | false => rw [write] at ok;cases ok
  | true =>
    rw [write] at ok
    cases payload : a.payload with
    | none => rw [payload] at ok;cases ok
    | some v =>
      rw [payload] at ok
      cases encoded : a.op.format.encode v with
      | none =>
        change (do let (m,t) ← a.op.format.encode v; pure (Update.mk a.span a.op.format m t)) =
          some w at ok
        rw [encoded] at ok;cases ok
      | some pair =>
        obtain ⟨raw,modified⟩ := pair
        change (do let (m,t) ← a.op.format.encode v; pure (Update.mk a.span a.op.format m t)) =
          some w at ok
        rw [encoded] at ok
        cases ok
        exact ⟨rfl,rfl,rfl,⟨rfl,Format.encoded encoded⟩,v,rfl,encoded⟩

end JsProof.Objects.DataViews

import ObjectDataViewIndex

/-! ECMA-262 (2025) §§25.1.3.14, 16–18. A contiguous unshared
byte range. All offsets are absolute. There is no alignment premise.
The frame law is pointwise even when two views refer to the same object. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.DataViews

structure Span where
  buffer : ObjectId
  start : Nat
  width : Nat
  little : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

def Access.span (a : Access) : Span :=
  ⟨a.buffer,a.position,a.op.format.width,a.little⟩

def Span.read (a : Span) (h : Bytes) : Nat :=
  pack (h a.buffer) a.little a.start a.width

def octet (little : Bool) (width word i : Nat) : UInt8 :=
  UInt8.ofNat (word / 256^(if little then i else width-1-i))

def Span.write (a : Span) (word : Nat) (h : Bytes) : Bytes := fun id pos =>
  if id = a.buffer ∧ a.start ≤ pos ∧ pos < a.start + a.width then
    octet a.little a.width word (pos-a.start)
  else h id pos

def Span.Apart (a b : Span) : Prop :=
  a.buffer ≠ b.buffer ∨ a.start + a.width ≤ b.start ∨ b.start + b.width ≤ a.start

structure Stores (a : Span) (word : Nat) (h k : Bytes) : Prop where
  inside : ∀ i, i < a.width → k a.buffer (a.start+i) = octet a.little a.width word i
  outside : ∀ id pos, id ≠ a.buffer ∨ pos < a.start ∨ a.start + a.width ≤ pos →
    k id pos = h id pos

variable {a b : Span} {h k t : Bytes} {word : Nat}

theorem Span.stores (a : Span) (word : Nat) (h : Bytes) : Stores a word h (a.write word h) := by
  constructor
  · intro i ok
    have yes : a.buffer = a.buffer ∧ a.start ≤ a.start+i ∧ a.start+i < a.start+a.width :=
      ⟨rfl,Nat.le_add_right _ _,Nat.add_lt_add_left ok _⟩
    rw [Span.write,ite_eq_left yes,Nat.add_sub_cancel_left]
  · intro id pos absent
    apply ite_eq_right
    rintro ⟨rfl,lo,hi⟩
    rcases absent with bad | bad | bad
    · exact bad rfl
    · exact (Nat.not_lt_of_ge lo) bad
    · exact (Nat.not_lt_of_ge bad) hi

theorem Stores.unique (s : Stores a word h k) (u : Stores a word h t) (id : ObjectId)
    (pos : Nat) : k id pos = t id pos := by
  by_cases inside : id = a.buffer ∧ a.start ≤ pos ∧ pos < a.start + a.width
  · obtain ⟨rfl,lo,hi⟩ := inside
    let i := pos - a.start
    have sum : a.start + i = pos := Nat.add_sub_of_le lo
    have lt : i < a.width := Nat.lt_of_add_lt_add_left (sum.symm ▸ hi)
    exact (sum ▸ s.inside i lt).trans (sum ▸ (u.inside i lt).symm)
  · have missing : id ≠ a.buffer ∨ pos < a.start ∨ a.start+a.width ≤ pos := by
      by_cases same : id = a.buffer
      · by_cases low : pos < a.start
        · exact .inr (.inl low)
        · exact .inr (.inr (Nat.le_of_not_gt fun hi => inside ⟨same,Nat.le_of_not_gt low,hi⟩))
      · exact .inl same
    exact (s.outside _ _ missing).trans (u.outside _ _ missing).symm

theorem pack_congr {r s : Nat → UInt8} {start width : Nat} (little : Bool)
    (agree : ∀ i, i < width → r (start+i) = s (start+i)) :
    pack r little start width = pack s little start width := by
  induction width generalizing start with
  | zero => rfl
  | succ n ih =>
    have left := agree 0 (Nat.zero_lt_succ n)
    have rest : ∀ i, i < n → r (start+1+i) = s (start+1+i) := by
      intro i hi
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact agree (i+1) (Nat.succ_lt_succ hi)
    rw [pack,pack,ih rest]
    exact congrArg (fun x : UInt8 => if little then x.toNat + 256 * pack s little (start+1) n
        else x.toNat * 256^n + pack s little (start+1) n) left

theorem pack_bound (r : Nat → UInt8) (little : Bool) (start width : Nat) :
    pack r little start width < 256^width := by
  induction width generalizing start with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have first : (r start).toNat < 256 := (r start).toNat_lt_size
    have tail := ih (start+1)
    rw [pack]
    cases little with
    | false =>
      change (r start).toNat * 256^n + pack r false (start+1) n < _
      rw [Nat.pow_succ,Nat.mul_comm (r start).toNat]
      apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left tail _)
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ first
    | true =>
      change (r start).toNat + 256 * pack r true (start+1) n < _
      rw [Nat.pow_succ',Nat.add_comm]
      apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left first _)
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ tail

theorem Span.bounded (a : Span) (h : Bytes) : a.read h < 256^a.width :=
  pack_bound ..

theorem Stores.framed (s : Stores a word h k) (apart : a.Apart b) :
    b.read k = b.read h := by
  apply pack_congr
  intro i small
  apply s.outside
  rcases apart with other | left | right
  · exact .inl (Ne.symm other)
  · exact .inr (.inr (Nat.le_trans left (Nat.le_add_right _ _)))
  · exact .inr (.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left small _) right))

private theorem splitBytes (word low high : Nat) :
    word % (low*high) = word % low + low*(word/low%high) := by
  rw [Nat.mod_eq_sub word (low*high),Nat.mod_eq_sub (word/low) high,Nat.mul_sub,
      ← Nat.add_sub_assoc (Nat.mul_le_mul_left low (Nat.mul_div_le (word/low) high)),
      Nat.mod_add_div,Nat.div_div_eq_div_mul,Nat.mul_assoc]

theorem pack_octets {r : Nat → UInt8} {start width word : Nat} {little : Bool}
    (source : ∀ i, i < width → r (start+i) = octet little width word i) :
    pack r little start width = word % 256^width := by
  induction width generalizing start word with
  | zero => rw [pack,Nat.pow_zero,Nat.mod_one]
  | succ n ih =>
    have head := source 0 (Nat.zero_lt_succ n)
    cases little with
    | false =>
      have tail : ∀ i, i < n → r (start+1+i) = octet false n word i := by
        intro i hi
        rw [Nat.add_assoc,Nat.add_comm 1,source (i+1) (Nat.succ_lt_succ hi)]
        unfold octet
        have eq : n+1-1-(i+1) = n-1-i := by
          rw [Nat.add_sub_cancel,Nat.sub_sub,Nat.add_comm 1]
        rw [eq]
        rfl
      rw [pack,ih tail]
      change (r (start+0)).toNat * 256^n + word % 256^n = _
      rw [head,octet,UInt8.toNat_ofNat']
      change word / 256^n % 256 * 256^n + word % 256^n = _
      rw [Nat.pow_succ,splitBytes,Nat.mul_comm (word / 256^n % 256),Nat.add_comm]
    | true =>
      have tail : ∀ i, i < n → r (start+1+i) = octet true n (word/256) i := by
        intro i hi
        rw [Nat.add_assoc,Nat.add_comm 1,source (i+1) (Nat.succ_lt_succ hi)]
        change UInt8.ofNat (word/256^(i+1)) = UInt8.ofNat (word/256/256^i)
        rw [Nat.div_div_eq_div_mul,Nat.pow_succ']
      rw [pack,ih tail]
      change (r (start+0)).toNat + 256 * (word / 256 % 256^n) = _
      rw [head,octet,UInt8.toNat_ofNat']
      change word / 1 % 256 + 256 * (word / 256 % 256^n) = _
      rw [Nat.div_one,Nat.pow_succ',splitBytes]

theorem Stores.recovered (s : Stores a word h k) : a.read k = word % 256^a.width :=
  pack_octets s.inside

theorem Span.roundtrip (a : Span) (h : Bytes) (word : Nat) (small : word < 256^a.width) :
    a.read (a.write word h) = word :=
  (a.stores word h).recovered.trans (Nat.mod_eq_of_lt small)

end JsProof.Objects.DataViews

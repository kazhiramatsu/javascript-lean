import Syntax

/- ECMA-262, 16th edition, §§6.1.4, 7.1.2, 7.2.11, 10.4.3.5 and 11.1.
   An index here is already a nonnegative integer. No property lookup on
   the prototype chain or implicit conversion is performed by this module. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

abbrev Text := List Nat

namespace Text

-- Surrogates, including unpaired ones, are ordinary code units.
def Valid (s : Text) := ∀ u ∈ s, u < 65536

-- A separate length obligation matters when constructing or concatenating strings.
def Representable (s : Text) := Valid s ∧ s.length ≤ 9007199254740991

def truth (s : Text) : Bool := decide (s ≠ [])
def equal (s t : Text) : Bool := decide (s = t)

-- none signals that there is no own indexed property. An enclosing
-- evaluator must not conclude that ordinary property access is harmless.
def unitAt (s : Text) (i : Nat) : Option Nat :=
  if h : i < s.length then some s[i] else none

def atUnit (s : Text) (i : Nat) : Option Text := (unitAt s i).map fun u => [u]

abbrev SurrogatePair (u v : Nat) : Prop :=
  0xD800 ≤ u ∧ u < 0xDC00 ∧ 0xDC00 ≤ v ∧ v < 0xE000

def pairPoint (u v : Nat) : Nat :=
  (u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000

private def decode (u : Nat) : Option Nat → Nat
  | some v => if SurrogatePair u v then pairPoint u v else u
  | none => u

-- Project the code point field of CodePointAt (§11.1.4), with none for
-- the undefined result of String.prototype.codePointAt outside the string.
def codePointAt (s : Text) (i : Nat) : Option Nat :=
  (unitAt s i).map fun u => decode u (unitAt s (i+1))

-- The precondition for UTF16EncodeCodePoint is cp ≤ 0x10FFFF.
def encode (cp : Nat) : Text :=
  if cp < 0x10000 then [cp] else
    [(cp - 0x10000) / 0x400 + 0xD800, (cp - 0x10000) % 0x400 + 0xDC00]

variable {s t : Text} {u v i cp : Nat}

theorem valid_append : Valid (s ++ t) ↔ Valid s ∧ Valid t := by
  constructor
  · exact fun h => ⟨fun x hx => h x (List.mem_append_left _ hx),
      fun x hx => h x (List.mem_append_right _ hx)⟩
  · rintro ⟨a, b⟩ x hx
    exact (List.mem_append.mp hx).elim (a x) (b x)

theorem valid_singleton : Valid [u] ↔ u < 65536 := by
  constructor
  · exact fun h => h u (.head _)
  · intro h x hx
    exact List.mem_singleton.mp hx ▸ h

@[simp] theorem truth_iff : truth s = true ↔ s ≠ [] := by simp [truth]

@[simp] theorem false_iff : truth s = false ↔ s = [] := by
  cases s <;> simp [truth]

@[simp] theorem equal_iff : equal s t = true ↔ s = t := by simp [equal]

@[simp] theorem unequal_iff : equal s t = false ↔ s ≠ t := by simp [equal]

theorem unitAt_get (h : i < s.length) : unitAt s i = some s[i] := dite_eq_left h

@[simp] theorem unitAt_none : unitAt s i = none ↔ s.length ≤ i := by
  unfold unitAt
  split
  next h => exact ⟨fun eq => (by cases eq), fun le => False.elim (Nat.not_lt_of_ge le h)⟩
  next h => exact ⟨fun _ => Nat.le_of_not_lt h, fun _ => rfl⟩

theorem unitAt_valid (hs : Valid s) (h : unitAt s i = some u) : u < 65536 := by
  unfold unitAt at h
  split at h
  next hi =>
    cases Option.some.inj h
    exact hs _ (List.getElem_mem hi)
  next => cases h

theorem atUnit_iff : atUnit s i = some t ↔ ∃ x, unitAt s i = some x ∧ t = [x] := by
  constructor
  · intro h
    unfold atUnit at h
    cases a : unitAt s i with
    | none => rw [a] at h; cases h
    | some x => rw [a] at h; exact ⟨x, rfl, (Option.some.inj h).symm⟩
  · rintro ⟨x, hx, rfl⟩
    unfold atUnit
    rw [hx]
    rfl

theorem atUnit_get (h : i < s.length) : atUnit s i = some [s[i]] :=
  atUnit_iff.mpr ⟨_, unitAt_get h, rfl⟩

@[simp] theorem atUnit_none : atUnit s i = none ↔ s.length ≤ i := by
  simp [atUnit]

theorem atUnit_valid (hs : Valid s) (h : atUnit s i = some t) :
    Representable t ∧ t.length = 1 := by
  obtain ⟨x, hx, rfl⟩ := atUnit_iff.mp h
  exact ⟨⟨valid_singleton.mpr (unitAt_valid hs hx), (by decide : 1 ≤ 9007199254740991)⟩, rfl⟩

@[simp] theorem codePointAt_none : codePointAt s i = none ↔ s.length ≤ i := by
  simp [codePointAt]

-- At a non-pair position the observed unit survives unchanged, even if
-- it is the low half of a pair beginning at the previous position.
def PointAt (s : Text) (i cp : Nat) : Prop :=
  ∃ x, unitAt s i = some x ∧
    ((∃ y, unitAt s (i+1) = some y ∧ SurrogatePair x y ∧ cp = pairPoint x y) ∨
      ((∀ y, unitAt s (i+1) = some y → ¬SurrogatePair x y) ∧ cp = x))

theorem codePointAt_iff : codePointAt s i = some cp ↔ PointAt s i cp := by
  constructor
  · intro h
    unfold codePointAt at h
    cases a : unitAt s i with
    | none => rw [a] at h; cases h
    | some x =>
      rw [a] at h
      have eq : cp = decode x (unitAt s (i+1)) := (Option.some.inj h).symm
      refine ⟨x, a, ?_⟩
      cases b : unitAt s (i+1) with
      | none =>
        rw [b] at eq
        exact .inr ⟨fun _ e => (by cases e), eq⟩
      | some y =>
        rw [b, decode] at eq
        split at eq
        next pair => exact .inl ⟨y, rfl, pair, eq⟩
        next nope =>
          refine .inr ⟨?_, eq⟩
          intro z e
          cases Option.some.inj e
          exact nope
  · rintro ⟨x, a, disj⟩
    have step : codePointAt s i = some (decode x (unitAt s (i+1))) := by
      rw [codePointAt, a]
      rfl
    rw [step]
    rcases disj with ⟨y, b, pair, rfl⟩ | ⟨unpaired, rfl⟩
    · rw [b, decode, ite_eq_left pair]
    · cases b : unitAt s (i+1) with
      | none => rfl
      | some y => rw [decode, ite_eq_right (unpaired y b)]

theorem codePointAt_pair (a : unitAt s i = some u) (b : unitAt s (i+1) = some v)
    (h : SurrogatePair u v) : codePointAt s i = some (pairPoint u v) :=
  codePointAt_iff.mpr ⟨u, a, .inl ⟨v, b, h, rfl⟩⟩

theorem codePointAt_unit (a : unitAt s i = some u)
    (h : ∀ y, unitAt s (i+1) = some y → ¬SurrogatePair u y) : codePointAt s i = some u :=
  codePointAt_iff.mpr ⟨u, a, .inr ⟨h, rfl⟩⟩

private theorem offset_lt {n base limit : Nat} (lo : base ≤ n) (hi : n < limit + base) :
    n - base < limit := by
  have lifted : n - base + base < limit + base := by rw [Nat.sub_add_cancel lo]; exact hi
  exact Nat.lt_of_add_lt_add_right lifted

theorem pairPoint_range (pair : SurrogatePair u v) :
    0x10000 ≤ pairPoint u v ∧ pairPoint u v < 0x110000 := by
  have a : u - 0xD800 < 0x400 := offset_lt pair.1 pair.2.1
  have b : v - 0xDC00 < 0x400 := offset_lt pair.2.2.1 pair.2.2.2
  have high := Nat.mul_le_mul_right 0x400 a
  rw [Nat.succ_mul] at high
  exact ⟨Nat.le_add_left _ _, Nat.add_lt_add_right
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left b _) high) 0x10000⟩

theorem codePointAt_bound (hs : Valid s) (h : codePointAt s i = some cp) : cp < 0x110000 := by
  obtain ⟨x, hx, pair | unit⟩ := codePointAt_iff.mp h
  · obtain ⟨y, _, hxy, rfl⟩ := pair
    exact (pairPoint_range hxy).2
  · cases unit.2
    exact Nat.lt_trans (unitAt_valid hs hx) (by decide)

theorem encoded_pair (lo : 0x10000 ≤ cp) (hi : cp < 0x110000) :
    SurrogatePair ((cp - 0x10000) / 0x400 + 0xD800) ((cp - 0x10000) % 0x400 + 0xDC00) := by
  have x : cp - 0x10000 < 0x400 * 0x400 := offset_lt lo hi
  have lead := (Nat.div_lt_iff_lt_mul (by decide : 0 < 0x400)).mpr x
  have trail := Nat.mod_lt (cp - 0x10000) (by decide : 0 < 0x400)
  exact ⟨Nat.le_add_left _ _, Nat.add_lt_add_right lead _, Nat.le_add_left _ _,
    Nat.add_lt_add_right trail _⟩

theorem encode_valid (hi : cp < 0x110000) : Valid (encode cp) := by
  unfold encode
  split
  next small => exact valid_singleton.mpr small
  next large =>
    have pair := encoded_pair (Nat.le_of_not_lt large) hi
    exact valid_append.mpr ⟨valid_singleton.mpr (Nat.lt_trans pair.2.1 (by decide)),
      valid_singleton.mpr (Nat.lt_trans pair.2.2.2 (by decide))⟩

-- This includes an isolated surrogate code point supplied by a Unicode escape.
theorem codePointAt_encode (hi : cp < 0x110000) : codePointAt (encode cp) 0 = some cp := by
  unfold encode
  split
  next => rfl
  next large =>
    have lo := Nat.le_of_not_lt large
    have h := codePointAt_pair (s := [(cp - 0x10000) / 0x400 + 0xD800,
      (cp - 0x10000) % 0x400 + 0xDC00]) (i := 0) (u := (cp - 0x10000) / 0x400 + 0xD800)
      (v := (cp - 0x10000) % 0x400 + 0xDC00) rfl rfl (encoded_pair lo hi)
    unfold pairPoint at h
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.mul_comm, Nat.div_add_mod,
      Nat.sub_add_cancel lo] at h
    exact h

theorem atUnit_some : (atUnit s i).isSome = true ↔ i < s.length := by
  cases Nat.lt_or_ge i s.length with
  | inl h =>
    rw [atUnit_get h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  | inr h =>
    rw [atUnit_none.mpr h]
    exact ⟨fun eq => (by cases eq), fun lt => False.elim (Nat.not_lt_of_ge h lt)⟩

theorem atUnit_truth (h : atUnit s i = some t) : truth t = true := by
  obtain ⟨_, _, rfl⟩ := atUnit_iff.mp h
  rfl

theorem truth_length : truth s = true ↔ 0 < s.length := by
  cases s with
  | nil => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | cons => exact ⟨fun _ => Nat.succ_pos _, fun _ => rfl⟩

private theorem unitAt_succ (x : Nat) (xs : Text) (j : Nat) :
    unitAt (x :: xs) (j+1) = unitAt xs j := by
  cases Nat.lt_or_ge j xs.length with
  | inl h =>
    rw [unitAt_get (s := x :: xs) (Nat.succ_lt_succ h), unitAt_get h]
    rfl
  | inr h =>
    rw [(unitAt_none (s := x :: xs) (i := j+1)).mpr (Nat.succ_le_succ h), unitAt_none.mpr h]

-- SameValueNonNumber compares lengths and code units, without normalization.
theorem equal_units : equal s t = true ↔
    s.length = t.length ∧ ∀ i, unitAt s i = unitAt t i := by
  rw [equal_iff]
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨size, same⟩
    induction s generalizing t with
    | nil => cases t <;> first | rfl | cases size
    | cons x xs ih =>
      cases t with
      | nil => cases size
      | cons y ys =>
        have first : some x = some y := same 0
        cases Option.some.inj first
        have tail : xs = ys := ih (Nat.succ.inj size) fun i =>
          (unitAt_succ _ _ i).symm.trans ((same (i+1)).trans (unitAt_succ _ _ i))
        exact congrArg (x :: ·) tail

/- StringLiteral, §12.9.4. Input consists of JsProof.bytes, one Char per
   byte. A successful read leaves all bytes after the matching quote in
   place. Decimal and legacy octal escapes are forbidden in strict code. -/

private def continuation (c : Char) : Option Nat := do
  guard (0x80 ≤ c.toNat && c.toNat ≤ 0xBF)
  return c.toNat - 0x80

-- Read a scalar and the number of extra source bytes beyond the first.
-- Reject overlong sequences, UTF-8 encodings of surrogates, and values
-- above U+10FFFF. A surrogate written as a JS escape is allowed.
private def raw (c : Char) (tail : List Char) : Option (Nat × Nat) := do
  let b := c.toNat
  if b < 0x80 then return (b, 0)
  guard (0xC2 ≤ b && b ≤ 0xF4)
  let c1 :: t1 := tail | none
  let d1 ← continuation c1
  if b < 0xE0 then return ((b - 0xC0) * 64 + d1, 1)
  let c2 :: t2 := t1 | none
  let d2 ← continuation c2
  if b < 0xF0 then
    let x := ((b - 0xE0) * 64 + d1) * 64 + d2
    guard (0x800 ≤ x && (x < 0xD800 || 0xE000 ≤ x))
    return (x, 2)
  let c3 :: _ := t2 | none
  let d3 ← continuation c3
  let x := (((b - 0xF0) * 64 + d1) * 64 + d2) * 64 + d3
  guard (0x10000 ≤ x && x ≤ 0x10FFFF)
  return (x, 3)

private def nibble (c : Char) : Option Nat :=
  if digit c then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

private def fixedHex : Nat → Nat → List Char → Option Nat
  | 0, value, _ => some value
  | _+1, _, [] => none
  | n+1, value, c :: cs => do
    let d ← nibble c
    fixedHex n (value * 16 + d) cs

-- The brace form permits arbitrary leading zeroes and requires a digit.
private def bracedHex (value count : Nat) : List Char → Option (Nat × Nat)
  | [] => none
  | '}' :: _ => if count = 0 then none else some (value, count)
  | c :: cs => do
    let d ← nibble c
    let next := value * 16 + d
    guard (next ≤ 0x10FFFF)
    bracedHex next (count+1) cs

private def identityEscape (c : Char) (cs : List Char) : Option (Option Nat × Nat) := do
  let (x, extra) ← raw c cs
  if x == 0x2028 || x == 0x2029 then return (none, extra+1)
  return (some x, extra+1)

-- The first component is absent for a line continuation. The second
-- component counts bytes after the backslash, including the escape tag.
private def escaped : List Char → Option (Option Nat × Nat)
  | [] => none
  | '\r' :: '\n' :: _ => some (none, 2)
  | '\r' :: _ | '\n' :: _ => some (none, 1)
  | '0' :: rest => if rest.head?.any digit then none else some (some 0, 1)
  | 'x' :: rest => do return (some (← fixedHex 2 0 rest), 3)
  | 'u' :: '{' :: rest => do
    let (x, digits) ← bracedHex 0 0 rest
    return (some x, digits + 3)
  | 'u' :: rest => do return (some (← fixedHex 4 0 rest), 5)
  | 'b' :: _ => some (some 8, 1)
  | 't' :: _ => some (some 9, 1)
  | 'n' :: _ => some (some 10, 1)
  | 'v' :: _ => some (some 11, 1)
  | 'f' :: _ => some (some 12, 1)
  | 'r' :: _ => some (some 13, 1)
  | c :: cs => if digit c then none else identityEscape c cs

private def readCode (c : Char) (cs : List Char) : Option (Option Nat × Nat) := do
  if c == '\\' then return ← escaped cs
  if c == '\n' || c == '\r' then none
  let (x, extra) ← raw c cs
  return (some x, extra)

-- The caller checks that c is not the matching closing delimiter.
-- The width check bounds the decoded length by the source byte count.
def chunk (c : Char) (cs : List Char) : Option (Text × Nat) :=
  match readCode c cs with
  | none => none
  | some (none, k) => some ([], k)
  | some (some x, k) =>
    if x < 0x110000 ∧ (encode x).length ≤ k+1 then some (encode x, k) else none

theorem chunk_ascii {c : Char} (cs : List Char) (small : c.toNat < 128)
    (safe : (c == '\\') = false) (newline : (c == '\n' || c == '\r') = false) :
    chunk c cs = some ([c.toNat],0) := by
  have r : raw c cs = some (c.toNat,0) := by
    unfold raw
    simp only [small, ↓reduceIte]
    rfl
  have narrow : c.toNat < 0x10000 := Nat.lt_trans small (by decide)
  have valid : c.toNat < 0x110000 := Nat.lt_trans small (by decide)
  rw [chunk, readCode, safe, newline]
  simp only [Bool.false_eq_true, ↓reduceIte, r]
  change (if c.toNat < 0x110000 ∧ (encode c.toNat).length ≤ 0+1 then
    some (encode c.toNat,0) else none) = _
  rw [encode, ite_eq_left narrow]
  exact ite_eq_left ⟨valid,Nat.le_refl 1⟩

private def scan (q : Char) : Nat → List Char → Text → Option (Text × List Char)
  | 0, _, _ | _+1, [], _ => none
  | n+1, c :: cs, acc =>
    if c = q then some (acc.reverse, cs) else
      match chunk c cs with
      | none => none
      | some (part, k) => scan q n (cs.drop k) (part.reverse ++ acc)

-- q is the already consumed quote. The input starts at the first byte
-- of the literal contents and must still include the closing quote.
def quoted (q : Char) (tail : List Char) : Option (Text × List Char) :=
  if q = '\'' ∨ q = '"' then scan q tail.length tail [] else none

-- A budget-free relation for the same lexical steps. It records exactly
-- where the first unescaped matching delimiter stops the string.
inductive Characters (q : Char) : List Char → Text → List Char → Prop where
  | close : Characters q (q :: rest) [] rest
  | step : c ≠ q → chunk c cs = some (part, k) →
      Characters q (cs.drop k) text rest → Characters q (c :: cs) (part ++ text) rest

variable {q c : Char} {tail cs rest : List Char} {part : Text} {k : Nat}

theorem chunk_valid (h : chunk c cs = some (part, k)) :
    Valid part ∧ part.length ≤ k+1 := by
  unfold chunk at h
  split at h
  next => cases h
  next =>
    cases Option.some.inj h
    exact ⟨fun _ mem => (by cases mem), Nat.zero_le _⟩
  next x extra eq =>
    split at h
    next ok =>
      cases Option.some.inj h
      exact ⟨encode_valid ok.1, ok.2⟩
    next => cases h

private theorem scan_sound {acc : Text} {n : Nat}
    (h : scan q n tail acc = some (s, rest)) :
    ∃ text, Characters q tail text rest ∧ s = acc.reverse ++ text := by
  induction n generalizing tail acc with
  | zero => cases h
  | succ n ih =>
    cases tail with
    | nil => cases h
    | cons c cs =>
      rw [scan] at h
      split at h
      next eq =>
        subst c
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨[], .close, (List.append_nil _).symm⟩
      next ne =>
        split at h
        next => cases h
        next part k read =>
          obtain ⟨text, valid, eq⟩ := ih h
          rw [List.reverse_append, List.reverse_reverse, List.append_assoc] at eq
          exact ⟨part ++ text, .step ne read valid, eq⟩

private theorem scan_complete (h : Characters q tail s rest) {n : Nat}
    (le : tail.length ≤ n) (acc : Text) :
    scan q n tail acc = some (acc.reverse ++ s, rest) := by
  induction h generalizing n acc with
  | close =>
    cases n with
    | zero => cases le
    | succ n => rw [scan, ite_eq_left rfl, List.append_nil]
  | @step c cs part k text rest ne read _ ih =>
    cases n with
    | zero => cases le
    | succ n =>
      have valid : (cs.drop k).length ≤ n := by
        rw [List.length_drop]
        exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_succ_le_succ le)
      rw [scan, ite_eq_right ne, read]
      have eq := ih valid (part.reverse ++ acc)
      rw [List.reverse_append, List.reverse_reverse, List.append_assoc] at eq
      exact eq

theorem quoted_iff : quoted q tail = some (s, rest) ↔
    (q = '\'' ∨ q = '"') ∧ Characters q tail s rest := by
  unfold quoted
  split
  next ok =>
    constructor
    · intro read
      obtain ⟨text, valid, eq⟩ := scan_sound read
      cases eq
      exact ⟨ok, valid⟩
    · rintro ⟨_, valid⟩
      exact scan_complete valid (Nat.le_refl _) []
  next bad =>
    exact ⟨fun h => (by cases h), fun h => False.elim (bad h.1)⟩

theorem quoted_valid (h : quoted q tail = some (s, rest)) : Valid s := by
  have chars := (quoted_iff.mp h).2
  clear h
  induction chars with
  | close => exact fun _ mem => by cases mem
  | step _ read _ ih => exact valid_append.mpr ⟨(chunk_valid read).1, ih⟩

-- The consumed prefix is measured in source bytes rather than decoded
-- units. In particular, an escaped quote cannot truncate the suffix.
theorem quoted_source (h : quoted q tail = some (s, rest)) :
    ∃ rawBytes, tail = rawBytes ++ q :: rest ∧ s.length ≤ rawBytes.length := by
  have chars := (quoted_iff.mp h).2
  clear h
  induction chars with
  | close => exact ⟨[], rfl, Nat.le_refl _⟩
  | @step c cs part k text rest ne read _ ih =>
    obtain ⟨bytes, cut, size⟩ := ih
    have remaining : 0 < cs.length - k := by
      rw [← List.length_drop, cut, List.length_append, List.length_cons]
      exact Nat.succ_pos _
    have enough : k ≤ cs.length := by
      cases Nat.lt_or_ge cs.length k with
      | inl smaller =>
        rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt smaller)] at remaining
        exact False.elim (Nat.lt_irrefl _ remaining)
      | inr ok => exact ok
    refine ⟨c :: (cs.take k ++ bytes), ?_, ?_⟩
    · rw [List.cons_append, List.append_assoc, ← cut, List.take_append_drop]
    · rw [List.length_append, List.length_cons, List.length_append, List.length_take,
        Nat.min_eq_left enough]
      have widths := Nat.add_le_add (chunk_valid read).2 size
      rw [Nat.succ_add] at widths
      exact widths

theorem quoted_shorter (h : quoted q tail = some (s, rest)) : rest.length < tail.length := by
  obtain ⟨bytes, cut, _⟩ := quoted_source h
  rw [cut, List.length_append, List.length_cons]
  exact Nat.le_add_left _ _

theorem quoted_representable (h : quoted q tail = some (s, rest))
    (bound : tail.length ≤ 9007199254740991) : Representable s := by
  obtain ⟨bytes, cut, size⟩ := quoted_source h
  rw [cut, List.length_append] at bound
  exact ⟨quoted_valid h, Nat.le_trans size (Nat.le_trans (Nat.le_add_right _ _) bound)⟩

theorem quoted_unique {other : List Char} (a : Characters q tail s rest)
    (b : Characters q tail t other) : s = t ∧ rest = other := by
  have x := scan_complete a (Nat.le_refl _) []
  have y := scan_complete b (Nat.le_refl _) []
  exact Prod.mk.inj (Option.some.inj (x.symm.trans y))

end Text
end JsProof.Values

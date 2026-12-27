import ObjectBufferCodec

/-! Deterministic readout for all permitted NaN encodings. An earlier
ambiguous byte prohibits a raw read. A matching floating read can
also use the most recent overlapping NaN store. This conservative
policy can reject a program that completely overwrites an earlier NaN. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.DataViews

abbrev History := List Update
abbrev Encoding := Update → Nat

def Span.apart (a b : Span) : Bool :=
  decide (a.buffer ≠ b.buffer ∨ a.start+a.width ≤ b.start ∨ b.start+b.width ≤ a.start)

theorem Span.apart_iff {a b : Span} : a.apart b = true ↔ a.Apart b := by
  rw [Span.apart,decide_eq_true_eq];rfl

def replay (pick : Encoding) : History → Bytes
  | [] => zeros
  | w :: ws => w.span.write (pick w) (replay pick ws)

def Admits (pick : Encoding) (history : History) : Prop :=
  ∀ w ∈ history,
    (w.variableNaN = false → pick w = w.word) ∧
    (w.variableNaN = true →
      w.format.decode (pick w % 256^w.span.width) = .primitive (.number .nan))

def clean (a : Span) : History → Bool
  | [] => true
  | w :: ws => (!w.variableNaN || w.span.apart a) && clean a ws

def recentNaN (a : Span) (f : Format) : History → Bool
  | [] => false
  | w :: ws =>
    if w.span.apart a then recentNaN a f ws
    else w.variableNaN && decide (w.span = a ∧ w.format = f)

def inspect (a : Span) (f : Format) (writes : History) : Option Value :=
  if clean a writes then some (f.decode (a.read (replay Update.word writes)))
  else if recentNaN a f writes then some (.primitive (.number .nan))
  else none

variable {history : History} {w : Update} {pick : Encoding} {a : Span}
    {f : Format} {result : Value}

theorem canonical (ok : ∀ w ∈ history, w.Valid) : Admits Update.word history := by
  intro w member
  obtain ⟨_,small,decoded⟩ := ok w member
  exact ⟨fun _ => rfl,fun flag => by rw [Nat.mod_eq_of_lt small];exact decoded flag⟩

theorem Admits.tail (ok : Admits pick (w :: history)) : Admits pick history :=
  fun u member => ok u (.tail _ member)

theorem recorded (pick : Encoding) (history : History) (w : Update) :
    Stores w.span (pick w) (replay pick history) (replay pick (w :: history)) :=
  w.span.stores _ _

theorem clean_bytes (ok : Admits pick history) (free : clean a history = true)
    (i : Nat) (inside : i < a.width) :
    replay pick history a.buffer (a.start+i) = replay Update.word history a.buffer (a.start+i) := by
  induction history with
  | nil => rfl
  | cons u us ih =>
    rw [clean,Bool.and_eq_true] at free
    have prior := ih ok.tail free.2
    cases status : u.variableNaN with
    | false =>
      have fixed := (ok u (.head _)).1 status
      rw [replay,replay,Span.write,Span.write,fixed]
      split
      · rfl
      · exact prior
    | true =>
      have distant : u.span.Apart a := by
        have yes := free.1
        rw [status] at yes
        exact Span.apart_iff.mp yes
      have outside : a.buffer ≠ u.span.buffer ∨ a.start+i < u.span.start ∨
          u.span.start + u.span.width ≤ a.start+i := by
        rcases distant with other | before | after
        · exact .inl (Ne.symm other)
        · exact .inr (.inr (Nat.le_trans before (Nat.le_add_right ..)))
        · exact .inr (.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) after))
      rw [(recorded pick us u).outside _ _ outside,(recorded Update.word us u).outside _ _ outside]
      exact prior

theorem recent_value (ok : Admits pick history) (last : recentNaN a f history = true) :
    f.decode (a.read (replay pick history)) = .primitive (.number .nan) := by
  induction history with
  | nil => cases last
  | cons u us ih =>
    rw [recentNaN] at last
    split at last
    next apart =>
      have disjoint : u.span.Apart a := Span.apart_iff.mp apart
      rw [(recorded pick us u).framed disjoint]
      exact ih ok.tail last
    next =>
      obtain ⟨flag,same⟩ := Bool.and_eq_true _ _ |>.mp last
      obtain ⟨sp,kind⟩ := of_decide_eq_true same
      rw [← sp,← kind,(recorded pick us u).recovered]
      exact (ok u (.head _)).2 flag

theorem inspect_exact (ok : Admits pick history)
    (read : inspect a f history = some result) :
    f.decode (a.read (replay pick history)) = result := by
  rw [inspect] at read
  split at read
  next visible =>
    cases read
    exact congrArg f.decode (pack_congr a.little (clean_bytes ok visible))
  next =>
    split at read
    next last => cases read; exact recent_value ok last
    next => cases read

theorem inspect_unique {left right : Encoding} (l : Admits left history) (r : Admits right history)
    (read : inspect a f history = some result) :
    f.decode (a.read (replay left history)) = f.decode (a.read (replay right history)) :=
  (inspect_exact l read).trans (inspect_exact r read).symm

theorem inspect_fresh (a : Span) (f : Format) :
    inspect a f [] = some (f.decode 0) := by
  change some (f.decode (pack (zeros a.buffer) a.little a.start a.width)) = _
  rw [pack_zero (bytes:=zeros) (fun _ => rfl)]

end JsProof.Objects.DataViews

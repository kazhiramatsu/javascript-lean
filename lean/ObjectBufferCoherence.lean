import ObjectBufferReplay

/-! ECMA-262 (2025) §§25.1.3.15–18, 29.6.1–2, 29.6.6 and 29.7.2.
In the isolated fragment all writes to a block are from one agent.
Agent order therefore orders all conflicts. A read cannot choose a
future write or skip an intervening write at the same byte location.
Each byte of a DataView read has its own source. No alignment or
multi-byte atomicity is assumed. Initialization supplies zero. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.DataViews.Isolated

def Hits (id : ObjectId) (pos : Nat) (w : Update) : Prop :=
  id = w.span.buffer ∧ w.span.start ≤ pos ∧ pos < w.span.start + w.span.width

def Clear (id : ObjectId) (pos : Nat) : History → Prop
  | [] => True
  | w :: ws => ¬ Hits id pos w ∧ Clear id pos ws

-- A history lists preceding writes from most to least recent. The
-- split at a source event identifies an occurrence even if two
-- writes produce identical bytes.
inductive ReadsFrom (pick : Encoding) (id : ObjectId) (pos : Nat) :
    History → UInt8 → Prop where
  | initial : Clear id pos history → ReadsFrom pick id pos history 0
  | write (newer older : History) (w : Update) :
      Clear id pos newer → Hits id pos w →
      ReadsFrom pick id pos (newer ++ w :: older)
        (octet w.span.little w.span.width (pick w) (pos-w.span.start))

variable {pick : Encoding} {id : ObjectId} {pos : Nat} {w : Update}
  {earlier later : History} {byte x y : UInt8}

theorem Clear.skipped (ok : Clear id pos later) (pick : Encoding) (earlier : History) :
    replay pick (later ++ earlier) id pos = replay pick earlier id pos := by
  induction later with
  | nil => rfl
  | cons w ws ih =>
    have miss := ok.1
    unfold Hits at miss
    rw [List.cons_append,replay,Span.write,ite_eq_right miss]
    exact ih ok.2

theorem ReadsFrom.value (ok : ReadsFrom pick id pos earlier byte) :
    replay pick earlier id pos = byte := by
  cases ok with
  | initial clear =>
    have unchanged := clear.skipped pick []
    rw [List.append_nil] at unchanged
    exact unchanged
  | write _ _ _ clear hit =>
    unfold Hits at hit
    rw [clear.skipped,replay,Span.write,ite_eq_left hit]

theorem ReadsFrom.lift (ok : ReadsFrom pick id pos earlier byte) (miss : ¬ Hits id pos w) :
    ReadsFrom pick id pos (w :: earlier) byte := by
  cases ok with
  | initial clear => exact .initial ⟨miss,clear⟩
  | write more old original clear hit =>
    exact .write (w :: more) old original ⟨miss,clear⟩ hit

theorem replay_source (pick : Encoding) (earlier : History) (id : ObjectId) (pos : Nat) :
    ReadsFrom pick id pos earlier (replay pick earlier id pos) := by
  induction earlier with
  | nil => exact .initial trivial
  | cons w ws ih =>
    rw [replay,Span.write]
    split
    next hit => exact .write [] ws w trivial hit
    next miss => exact ih.lift miss

theorem reads_iff : ReadsFrom pick id pos earlier byte ↔ replay pick earlier id pos = byte := by
  constructor
  · exact ReadsFrom.value
  · rintro rfl
    exact replay_source _ _ _ _

theorem ReadsFrom.unique (a : ReadsFrom pick id pos earlier x)
    (b : ReadsFrom pick id pos earlier y) : x = y :=
  a.value.symm.trans b.value

def Coherent (pick : Encoding) (earlier : History) (a : Span) (values : Bytes) : Prop :=
  ∀ i, i < a.width →
    ReadsFrom pick a.buffer (a.start+i) earlier (values a.buffer (a.start+i))

theorem coherent_replay (pick : Encoding) (earlier : History) (a : Span) :
    Coherent pick earlier a (replay pick earlier) :=
  fun _ _ => replay_source _ _ _ _

theorem Coherent.word {a : Span} {values : Bytes} (ok : Coherent pick earlier a values) :
    a.read (replay pick earlier) = a.read values :=
  pack_congr a.little (fun i hit => (ok i hit).value)

end JsProof.Objects.DataViews.Isolated

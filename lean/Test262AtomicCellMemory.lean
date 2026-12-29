import Test262AtomicCellTrace

/-!
The initial allocation is outside this trace. For one agent with an isolated fixed span, each read sees the bytes from the current state. The trace of a private block contains no shared-memory events. The shared projection distinguishes seq-cst operations from unordered typed-array reads and writes, and carries the no-tear flag. General racing executions are outside this relation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicCell
open Objects.TypedArrays (Element Witness Fixed)
open Objects.DataViews (Format Span Stores Bytes octet residue residue_bound zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open TypedArrayResize (format)

inductive Order where
  | seqCst | unordered
  deriving Repr, DecidableEq

/-- A projection to observed data events. An atomic read-modify-write
occupies one position and carries both values. -/
structure Event where
  order : Order
  noTear : Bool
  span : Span
  read : Option Nat
  write : Option Nat

def Record.event (f : Format) (a : Span) (r : Record) : Event :=
  ⟨if r.call.step.atomic then .seqCst else .unordered,
   r.call.step.atomic || !f.big,a,
   if r.reply.move = .write then none else some r.prior,
   if r.reply.move = .read then none else some r.reply.word⟩

def events (shared : Bool) (f : Format) (a : Span) (rs : List Record) : List Event :=
  if shared then rs.map (Record.event f a) else []

theorem events_count (shared : Bool) (f : Format) (a : Span) (rs : List Record) :
    (events shared f a rs).length = if shared then rs.length else 0 := by
  cases shared
  · rfl
  · exact List.length_map _

theorem Record.sequential (r : Record) (atomic : r.call.step.atomic = true) :
    (r.event f a).order = .seqCst ∧ (r.event f a).noTear = true := by
  rw [Record.event,atomic]
  exact ⟨rfl,rfl⟩

theorem Record.modify (r : Record) (move : r.reply.move = .modify) :
    (r.event f a).read = some r.prior ∧ (r.event f a).write = some r.reply.word := by
  rw [Record.event,move]
  exact ⟨rfl,rfl⟩

def Record.commit (a : Span) (h : Bytes) (r : Record) : Bytes :=
  if r.reply.move = .read then h else a.write r.reply.word h

theorem Record.framed {a b : Span} (r : Record) (h : Bytes) (apart : a.Apart b) :
    b.read (r.commit a h) = b.read h := by
  rw [Record.commit]
  split
  · rfl
  · exact (a.stores _ h).framed apart

theorem Record.observes {a : Span} {r : Record} {f : Format} (ok : r.Checked f) (width : a.width = f.width)
    (prior : a.read h = r.prior) :
    a.read (r.commit a h) = r.reply.word := by
  rw [Record.commit]
  split
  next read => exact prior.trans (ok.1.same_word read).symm
  next =>
    apply a.roundtrip
    have bound := a.bounded h
    rw [prior,width] at bound
    rw [width]
    exact ok.1.bounded bound

def commit (a : Span) : List Record → Bytes → Bytes
  | [],h => h
  | r :: rs,h => commit a rs (r.commit a h)

/-- Single-agent byte semantics. Each prior is read from the state at
that point in agent order. There are no intervening outside writes. -/
inductive Serial (f : Format) (a : Span) : List Record → Bytes → Bytes → Prop where
  | nil : Serial f a [] h h
  | cons : a.read h = r.prior → r.Checked f →
      Serial f a rs (r.commit a h) k →
      Serial f a (r::rs) h k

theorem Serial.exact (ok : Serial f a rs h k) : commit a rs h = k := by
  induction ok with
  | nil => rfl
  | cons _ _ _ ih => exact ih

theorem Serial.deterministic (a₁ : Serial f a rs h k) (a₂ : Serial f a rs h t) : k = t :=
  a₁.exact.symm.trans a₂.exact

theorem Serial.frame (ok : Serial f a rs h k) (apart : a.Apart b) : b.read k = b.read h := by
  induction ok with
  | nil => rfl
  | cons _ _ _ ih => exact ih.trans (Record.framed _ _ apart)

theorem Executes.realized (ok : Executes f code initial log)
    (width : a.width = f.width) (seen : a.read h = initial) :
    Serial f a log.records h (commit a log.records h) ∧
      a.read (commit a log.records h) = log.final := by
  induction ok generalizing h with
  | done => exact ⟨.nil,seen⟩
  | @next before reply tail more c first test _ ih =>
    let r : Record := ⟨c,before,reply⟩
    have verified : r.Checked f := ⟨first,test⟩
    have stored := Record.observes verified width seen
    obtain ⟨exec,final⟩ := ih stored
    exact ⟨.cons seen verified exec,final⟩

theorem Serial.replay (ok : Serial f a rs h k) (width : a.width = f.width) :
    Executes f (rs.map Record.call) (a.read h) ⟨rs,a.read k⟩ := by
  induction ok with
  | nil => exact .done
  | cons prior checked _ ih =>
    rw [Record.observes checked width prior] at ih
    rw [List.map_cons,prior]
    exact .next checked.1 checked.2 ih

theorem Serial.claims (ok : Serial f a rs h k) (width : a.width = f.width)
    (mem : r ∈ rs) : r.call.check.Observed (f.box r.reply.result) :=
  ((ok.replay width).entry mem).2

end JsProof.Test262.AtomicCell

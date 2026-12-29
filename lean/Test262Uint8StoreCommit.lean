import Test262Uint8StoreWindow

/-!
An execution commits the byte image before reporting a syntax error. The factory uses a fresh fixed view. Shared by hex and Base64 clients.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Store
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Move JsProof.Objects.DataViews
open JsProof.Objects.Uint8Text

/-- From, setFrom and to return different shapes. A failing factory has
no destination. A failed set operation still exposes its changed view. -/
inductive Output where
  | fresh (bytes : List Nat)
  | stored (target : Target) (result : Report)
  | syntax (target : Option Target)
  | string (result : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def create (r : Decoded) : Output :=
  if r.syntaxError then .syntax none else .fresh r.bytes

def commit (b : Target) (r : Decoded) : Output :=
  let changed := b.put r.bytes
  match r.answer with
  | none => .syntax (some changed)
  | some counts => .stored changed counts

structure Viewed (b : Target) : Prop where
  allocate : Slots.create false b.bytes.length none = some (.array b.bytes.length none)
  observed : inspect (.byteLength false) (some (.array b.bytes.length none)) =
    .normal (sizeValue b.bytes.length)
  witness : ∀ id, (b.record id).outOfBounds = false ∧ (b.record id).length = some b.view.length
  source : ∀ id, ∃ h, paint id 0 b.bytes zeros = some h ∧ ∀ le, Points id le h 0 b.bytes

theorem Ready.viewed (ok : Ready b) : Viewed b := by
  refine ⟨ok.allocated,rfl,b.live,?_⟩
  intro id
  obtain ⟨h,writes⟩ := paint_total id 0 zeros ok.2
  exact ⟨h,writes,fun le => painted (paint_sound writes le) ok.2⟩

/-- The intrinsic constructor allocates a Uint8Array of exactly the decoded
length, independently of the static call's receiver. -/
inductive Created (r : Decoded) : Output → Prop where
  | failed : r.syntaxError = true → Created r (.syntax none)
  | success : r.syntaxError = false → Viewed (.full r.bytes) → Created r (.fresh r.bytes)

theorem create_iff (limits : Bounded n (2^53-1) r) : create r = out ↔ Created r out := by
  rw [create]
  constructor
  · intro eq
    split at eq
    next bad => cases eq; exact .failed bad
    next valid =>
      cases eq
      apply Created.success (Bool.eq_false_iff.mpr valid)
      apply Ready.viewed
      have len : r.bytes.length < 2^53 := Nat.lt_of_le_of_lt limits.writes (by decide)
      rw [Ready,Target.bytes,Target.full,List.nil_append,List.append_nil]
      exact ⟨len,limits.octets⟩
  · intro run
    cases run with
    | failed bad => exact ite_eq_left bad
    | success yes _ => rw [yes]; rfl

inductive Returns (b : Target) (r : Decoded) : Output → Prop where
  | threw : r.syntaxError = true → Returns b r (.syntax (some (b.put r.bytes)))
  | normal : r.syntaxError = false →
    Returns b r (.stored (b.put r.bytes) ⟨r.read,r.written⟩)

structure Committed (b : Target) (r : Decoded) (out : Output) : Prop where
  start : Ready b
  source : Viewed b
  writes : ∀ id, ∃ h t, Copied b r id h t
  unchanged : (b.put r.bytes).view.length = b.view.length ∧
    (b.put r.bytes).bytes.length = b.bytes.length
  finish : Returns b r out

theorem commit_iff (limits : Bounded n b.view.length r) :
    ready b = true ∧ commit b r = out ↔ Committed b r out := by
  rw [ready_iff]
  constructor
  · rintro ⟨safe,rfl⟩
    refine ⟨safe,safe.viewed,copy safe limits,b.kept limits.writes,?_⟩
    rw [commit,Decoded.answer]
    cases yes : r.syntaxError
    · exact .normal yes
    · exact .threw yes
  · intro run
    refine ⟨run.start,?_⟩
    cases run.finish with
    | threw yes => rw [commit,Decoded.answer,yes]; rfl
    | normal no => rw [commit,Decoded.answer,no]; rfl

theorem Committed.abrupt (run : Committed b r (.syntax (some out))) :
    r.syntaxError = true ∧ out = b.put r.bytes ∧ ∀ id, ∃ h t, Copied b r id h t := by
  cases run.finish with
  | threw yes => exact ⟨yes,rfl,run.writes⟩

theorem Committed.normal (run : Committed b r (.stored out counts)) :
    r.syntaxError = false ∧ out = b.put r.bytes ∧ counts = ⟨r.read,r.written⟩ ∧
    ∀ proto, (reportObject proto counts).own readKey = some (.fresh (sizeValue r.read)) ∧
      (reportObject proto counts).own writtenKey = some (.fresh (sizeValue r.written)) := by
  cases run.finish with
  | normal yes => exact ⟨yes,rfl,rfl,fun _ => (reported _ _).2.2⟩

end JsProof.Test262.Uint8Store

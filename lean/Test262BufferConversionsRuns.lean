import Test262BufferConversionsContents

/-!
The checked linear certificate covers the full input product, every admitted coercion callback pair, the independent reference copy and all registered rejection families.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferConversions
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock

structure GoodLength (e : Entry) (a : Resolved) : Prop where
  value : ResolvedBy .transfer e.row a
  selected : padded e = true ↔ ∃ t, a.padded = some t
  success : ∀ x f, Uses a x f →
    transfer .immutable (Lock.receiver 8 none) x.convert [] =
      some (frozen none e.row.expected.toNat,f.after .length [])
  length : inspect (.byteLength false) (some (.array e.row.expected.toNat none)) =
    .normal (sizeValue e.row.expected.toNat)

structure GoodPair (e d : Entry) (a z : Resolved) : Prop where
  start : ResolvedBy .slice e.row a
  stop : ResolvedBy .slice d.row z
  first : padded e = true ↔ ∃ t, a.padded = some t
  last : padded d = true ↔ ∃ t, z.padded = some t
  success : ∀ x y f g, Uses a x f → Uses z y g →
    Window.slice (Lock.receiver 32 none) (x.hook .start) (y.hook .stop) [] =
      some (.ok (portion e.row d.row),Lock.receiver 32 none,g.after .stop (f.after .start []))
  length : inspect (.byteLength false) (some (Window.target (portion e.row d.row)).slots) =
    .normal (sizeValue (expected e.row d.row))
  immutable : enter .getter (some (Window.target (portion e.row d.row))) = .observed true
  view : (Move.live 2 (expected e.row d.row) none).length = some (expected e.row d.row)
  referencePlan : (reference a z).script =
    (List.range (expected e.row d.row)).map (fun i => ArrayEdit.Action.copy 4 5
      (offset e.row.expected+i) i) ++ [.resize 5 (expected e.row d.row)]
  bytesEqual : ∀ h k, Filled h → Filled k → ∀ le i, i < expected e.row d.row →
    Move.peek 2 (Slice.copy 0 2 (offset e.row.expected) (expected e.row d.row) h) le i =
      Move.peek 0 k le ((reference a z).start+i)

structure Transfers (xs : List Entry) : Prop where
  defaults : transfer .immutable (Lock.receiver 8 none) sameLength ([] : Trace) =
    some (frozen none 8,[])
  lengths : ∀ e ∈ xs, ∃ a, GoodLength e a
  rejected : ∀ x f err, RejectedLength x f err →
    transfer .immutable (Lock.receiver 8 none) x.convert [] =
      some (⟨Lock.receiver 8 none,.error err⟩,f.after .length [])

structure Slices (xs : List Entry) : Prop where
  defaults : Window.slice (Lock.receiver 8 none) Window.omitted Window.omitted ([] : Trace) =
    some (.ok ⟨0,8⟩,Lock.receiver 8 none,[])
  source : ∃ h, Filled h ∧ ∀ le, Move.Painted 0 le 0 (BufferCopy.patternAt 0 8) DataViews.zeros h
  pairs : ∀ e ∈ xs, ∀ d ∈ xs, ∃ a z, GoodPair e d a z
  lower : ∀ x f err, Rejects x f err → ∀ other,
    Window.slice (Lock.receiver 32 none) (x.hook .bad) other [] =
      some (.error err,Lock.receiver 32 none,f.after .bad [])
  upper : ∀ i : Nat, i < 4 → ∃ h : i % xs.length < xs.length,
    ∃ a, ResolvedBy .slice (xs[i % xs.length]).row a ∧ ∀ x f err, Rejects x f err →
    let y := Arg.input .value (.primitive a.raw)
    Window.slice (Lock.receiver 32 none) (y.hook .good) (x.hook .bad) [] =
      some (.error err,Lock.receiver 32 none,f.after .bad (Form.value.after .good []))

def Runs (p : Program) : Prop :=
  Within p ∧ match p.family with
    | .transfer => Transfers p.rows
    | .slice => Slices p.rows

theorem pair (left : ResolvedBy .slice e.row a) (right : ResolvedBy .slice d.row z) :
    GoodPair e d a z where
  start := left
  stop := right
  first := pad_iff left
  last := pad_iff right
  success := fun _ _ _ _ x y => sliced left right x y []
  length := (Window.created (portion e.row d.row)).2.2
  immutable := (Window.created _).1
  view := Move.live_length _ _ _
  referencePlan := reference_schedule left right
  bytesEqual := fun _ _ w1 w2 le _ valid => fresh_same left right w1 w2 le valid

theorem runs (ok : check p = true) : Runs p := by
  obtain ⟨size,rows⟩ := (check_iff _).mp ok
  refine ⟨size,?_⟩
  cases tag : p.family <;> rw [tag] at rows
  case transfer =>
    refine ⟨first_freeze _ _ _ (by decide),?_,fun _ _ _ err => err.abrupt⟩
    intro e mem
    obtain ⟨a,valid⟩ := rows.at_entry mem
    exact ⟨a,valid,pad_iff valid,valid.moved_all,rfl⟩
  case slice =>
    refine ⟨Window.full _ _ _ _,make32.2,?_,fun _ _ _ bad => bad.low,?_⟩
    · intro e left d right
      obtain ⟨a,lo⟩ := rows.at_entry left
      obtain ⟨z,hi⟩ := rows.at_entry right
      exact ⟨a,z,pair lo hi⟩
    · intro i below
      obtain ⟨h,_,a,valid⟩ := rows.partner size.1 below
      exact ⟨h,a,valid,fun _ _ _ err => err.high valid⟩

theorem runs_iff : check p = true ↔ Runs p := by
  refine ⟨runs,?_⟩
  intro ok
  refine (check_iff _).mpr ⟨ok.1,rows_iff.mp ?_⟩
  apply (checked_all _ _).mpr
  intro e mem
  apply (allowed_iff _ _).mpr
  have out := ok.2
  cases tag : p.family <;> rw [tag] at out
  case transfer =>
    obtain ⟨a,good⟩ := out.lengths e mem
    exact ⟨a,good.value⟩
  case slice =>
    obtain ⟨a,_,good⟩ := out.pairs e mem e mem
    exact ⟨a,good.start⟩

end JsProof.Test262.BufferConversions

import Test262TypedTrackingCells

/-!
An unshared length-tracking view with optional initial contiguous writes.
The observer is insensitive to which permitted NaN encodings were stored.
Lengths in these small source adapters are exactly representable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTracking
open Values Objects
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open TypedArrayStates (Layout targetId bufferId target)
open TypedArrayResize (format codec)
open DataViews (Bytes History Encoding Update Admits replay zeros pack pack_zero pack_congr)
open Resizable (Block Resize resized)
open TypedWith (Image)

open TypedColumn (normalize Writes)

structure Shape where
  count : Nat
  maximum : Nat
  next : Nat
  seed : Option Column := none
  deriving Repr, Lean.ToExpr, DecidableEq

def Shape.fits (s : Shape) := s.count ≤ s.maximum ∧ s.next ≤ s.maximum ∧ s.maximum ≤ 10

instance (s : Shape) : Decidable (s.fits) := by unfold Shape.fits; infer_instance

def Shape.check (s : Shape) (e : Element) := match s.seed with
  | none => true
  | some xs => decide (xs.length = s.count ∧ normalize e xs = some xs)

def Shape.initial (s : Shape) (e : Element) := s.seed.getD (pad (zero e) s.count [])
def Shape.final (s : Shape) (e : Element) := pad (zero e) s.next (s.initial e)
def Shape.old (s : Shape) (e : Element) (h : Bytes) := block e s.count s.maximum h
def Shape.post (s : Shape) (e : Element) (h : Bytes) :=
  resized bufferId (s.old e h) (s.next*e.bytes)

structure Origin (s : Shape) (e : Element) (le : Bool) (log : History) : Prop where
  legal : s.fits
  object : TypedArrays.Region.Constructed (init e) targetId s.count (.ok (witness e s.count),s.count)
  writes : match s.seed with
    | none => log = []
    | some xs => Writes (witness e s.count) le 0 xs xs [] log
  assignments : ∀ i, i < s.count → TypedSearch.KeyProof i ∧
    TypedArrayIndex.Valid (witness e s.count) (.ofNat i) i
  admissible : Admits Update.word log
  cells : ∀ pick, Admits pick log → Seen e s.count le (replay pick log) (s.initial e)

structure Transition (s : Shape) (e : Element) (le : Bool) (h : Bytes) : Prop where
  before : Image (snap e s.count le h) (s.initial e)
  resize : Resize bufferId (s.old e h) (s.next*e.bytes) true (true,s.post e h)
  after : Image (snap e s.next le (s.post e h).data) (s.final e)

variable {s : Shape} {e : Element} {le : Bool} {log : History}

theorem initialized (ok : s.fits) (legal : s.check e = true) (le : Bool) :
    ∃ log, Origin s e le log := by
  have position : ∀ i, i < s.count → TypedSearch.KeyProof i ∧
      TypedArrayIndex.Valid (witness e s.count) (.ofNat i) i := by
    intro i before
    have key := TypedSearch.key_proof (Nat.lt_of_lt_of_le before (Nat.le_trans ok.1 ok.2.2))
    exact ⟨key,key.valid _ _ (sized e _) before⟩
  unfold Shape.check at legal
  cases seed : s.seed with
  | none =>
    refine ⟨[],ok,created _ _,?_,position,(fun _ mem => by cases mem),fun _ _ => ?_⟩
    · rw [seed]
    · rw [Shape.initial,seed];exact fresh _ _ _
  | some xs =>
    rw [seed] at legal
    obtain ⟨length,decoded⟩ := of_decide_eq_true legal
    obtain ⟨history,built⟩ := (TypedColumn.normalize_iff.mp decoded).written
      (w:=witness e s.count) le 0 []
    refine ⟨history,ok,created _ _,?_,position,built.admits,fun pick allowed => ?_⟩
    · rw [seed];exact built
    rw [Shape.initial,seed]
    refine ⟨length,fun i v hit => ?_⟩
    have result := built.read (j:=i) (v:=v) allowed hit
    rw [Nat.zero_add] at result
    exact result

theorem Origin.transfer (ok : Origin s e le log) {pick : Encoding} (valid : Admits pick log) :
    Transition s e le (replay pick log) := by
  have bounds := ok.legal
  have event := extend bounds.2.1 e s.count (replay pick log)
  have current := ok.cells pick valid
  exact ⟨current.view (Nat.le_trans bounds.1 bounds.2.2),
    event,(current.resize event).view (Nat.le_trans bounds.2.1 bounds.2.2)⟩
end JsProof.Test262.TypedTracking

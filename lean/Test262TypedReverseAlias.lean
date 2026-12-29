import Test262TypedReversePaint

/-!
One run mutates the shorter view and preserves index four of the longer
one. The next initializes new values and reverses the longer view. Both
assertions in each run observe the same post-state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedReverse
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Mirror (window upper exchange)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)
open TypedSwaps (Row Cells Blank Common Complete Steps)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout bufferId targetId target secondId)
open TypedArrayBrands (Entry resolve number)
open TypedSpan (Every every)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat family)

def receiver (e : Element) (long : Bool) :=
  if long then witness e secondId 5 else witness e targetId 4

def count (long : Bool) : Nat := if long then 5 else 4

structure Turn where
  xs : Column
  last : Datum
  short : Column
  wide : Column
  deriving Repr, Lean.ToExpr

structure Plan where
  first : Turn
  second : Turn
  deriving Repr, Lean.ToExpr

def Turn.input (p : Turn) := TypedSwaps.set (row p.xs) 4 p.last

def Turn.check (p : Turn) (long : Bool) (e : Element) :=
  let after := window p.input (count long) 0
  decide (p.xs.length = 4 ∧ p.short.length = 4 ∧ p.wide.length = 5 ∧
    TypedColumn.normalize e p.xs = some p.xs ∧ lane e p.last = some p.last) &&
    matchesFrom after 0 p.short && matchesFrom after 0 p.wide

structure Turn.Run (p : Turn) (long : Bool) (e : Element) (le : Bool) (s t : History) : Prop where
  actions : ∃ a b, Assignments (witness e targetId 4) le 0 p.xs s a ∧
    Assignments (witness e secondId 5) le 4 [p.last] a b ∧
    Complete (receiver e long) le (count long) 5 p.input b t (.object (receiver e long).id)
  shortView : Compared (witness e targetId 4) le t p.short
  longView : Compared (witness e secondId 5) le t p.wide
  valid : Valid t

variable {p : Turn} {long le : Bool} {e : Element} {s t : History}

theorem Turn.execute (checked : p.check long e = true) (le : Bool) (initial : Valid s)
    (a : Prepared e targetId 4 (some 4)) (b : Prepared e secondId 5 (some 5)) :
    ∃ t, p.Run long e le s t := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨nx,ns,nw,input,last⟩,shortView⟩,longView⟩ := checked
  have ready : Normalized (witness e targetId 4).view.element p.xs p.xs :=
    TypedColumn.normalize_iff.mp input
  have readyLast : Normalized (witness e secondId 5).view.element [p.last] [p.last] :=
    .cons (TypedColumn.lane_iff.mp last) .nil
  obtain ⟨r,one⟩ := ready.written (w:=witness e targetId 4) le 0 s
  obtain ⟨u,two⟩ := readyLast.written (w:=witness e secondId 5) le 4 r
  have post := (initialized initial nx one).alias (v:=witness e secondId 5) ⟨rfl,rfl,rfl⟩
  have all : Cells (witness e secondId 5) le 5 p.input u := extended post last two
  have shape : Cells (receiver e long) le 5 p.input u :=
    all.alias (by cases long <;> exact ⟨rfl,rfl,rfl⟩)
  have len : (receiver e long).length = some (count long) := by
    cases long
    · exact a.size
    · exact b.size
  have names : TypedSwaps.Named (count long) := by
    cases long
    · exact a.names
    · exact b.names
  obtain ⟨t,done⟩ := TypedSwaps.execute (by cases long <;> decide : count long ≤ 5) len names shape
  have writeA := assigned a.size a.names (by rw [nx];decide) one
  have writeB := assigned b.size b.names (Nat.le_refl 5) two
  have left := done.finished.alias (v:=witness e targetId 4) (by cases long <;> exact ⟨rfl,rfl,rfl⟩)
  have right := done.finished.alias (v:=witness e secondId 5) (by cases long <;> exact ⟨rfl,rfl,rfl⟩)
  exact ⟨t,⟨r,u,writeA,writeB,done⟩,compared a.size a.names (by decide) left ns shortView,
    compared b.size b.names (by decide) right nw longView,done.finished.valid⟩

def Plan.check (q : Plan) (e : Element) := q.first.check false e && q.second.check true e

structure Coupled (q : Plan) (e : Element) (le : Bool) (s t : History) : Prop where
  small : Prepared e targetId 4 (some 4)
  large : Prepared e secondId 5 (some 5)
  shared : Together e 4 5
  runs : ∃ r, q.first.Run false e le s r ∧ q.second.Run true e le r t

inductive Chain (q : Plan) (le : Bool) : List Element → History → History → Prop where
  | nil : Chain q le [] r r
  | cons : Coupled q k le x r → Chain q le tail r y → Chain q le (k::tail) x y

theorem coupled {q : Plan} (le : Bool) {es : List Element} (initial : Valid s)
    (legal : ∀ e ∈ es, q.check e = true) : ∃ t, Chain q le es s t ∧ Valid t := by
  induction es generalizing s with
  | nil => exact ⟨s,.nil,initial⟩
  | cons e es ih =>
    have a := explicitCount e targetId (n:=4) (by decide)
    have b := explicitCount e secondId (n:=5) (by decide)
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (legal e (.head _))
    obtain ⟨u,first⟩ := Turn.execute left le initial a b
    obtain ⟨v,second⟩ := Turn.execute right le first.valid a b
    obtain ⟨t,run,post⟩ := ih second.valid (fun k hit => legal k (.tail _ hit))
    exact ⟨t,.cons ⟨a,b,together a b,u,first,second⟩ run,post⟩
end JsProof.Test262.TypedReverse

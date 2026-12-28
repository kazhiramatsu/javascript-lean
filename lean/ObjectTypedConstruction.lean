import ObjectConstructorRealm
import ObjectTypedSpecies
import ObjectDataViewIndex

/-!
ECMA-262 (2025) §§23.2.5.1–23.2.5.1.6, §10.1.14.
Construct on an already prepared argument list. In the object case
prototype lookup precedes initialization. Length arguments first use
ToIndex. The projection covers live fixed buffers, live zero-filled
source views, and lists or array-likes with known successful reads and
conversions. It observes geometry, identities and ordinary properties.
Resource exhaustion and unsupported conversions are left open.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Construction
open Values

open ConstructorRealm (Ops Default instanceObject)
open Outcome (after Follows)

inductive Argument where
  | absent
  | count (n : Nat)
  | buffer (id : ObjectId) (bytes : Nat)
  | copy (source : Witness)
  | arrayLike (n : Nat)
  | iterable (n : Nat)
  deriving Repr, Lean.ToExpr

def Argument.accepts : Argument → Bool
  | .count n => decide (n ≤ ArraySearch.limit)
  | _ => true

def Argument.Prepared : Argument → Prop
  | .count n => DataViews.toIndex (Number.ofNat n) = .ok n
  | _ => True

theorem prepared_iff {a : Argument} : a.accepts = true ↔ a.Prepared := by
  cases a with
  | count n =>
    rw [Argument.accepts,Argument.Prepared,decide_eq_true_eq]
    exact ⟨DataViews.index_natural,fun h => (DataViews.toIndex_iff.mp h).2⟩
  | _ => exact ⟨fun _ => trivial,fun _ => rfl⟩

structure Geometry where
  attach : Option ObjectId
  count : Nat
  deriving Repr, Lean.ToExpr

def layout (e : Element) : Argument → Option Geometry
  | .absent => some ⟨none,0⟩
  | .count n | .arrayLike n | .iterable n => some ⟨none,n⟩
  | .buffer id n =>
    if n % e.bytes = 0 then some ⟨some id,n / e.bytes⟩ else none
  | .copy w => do
    let n ← w.length
    guard (decide (Species.big w.view.element = Species.big e))
    return ⟨none,n⟩

inductive Initialized (e : Element) : Argument → Geometry → Prop where
  | absent : Initialized e .absent ⟨none,0⟩
  | count : Initialized e (.count n) ⟨none,n⟩
  | arrayLike : Initialized e (.arrayLike n) ⟨none,n⟩
  | iterable : Initialized e (.iterable n) ⟨none,n⟩
  | attached : n % e.bytes = 0 → n / e.bytes * e.bytes = n →
      Initialized e (.buffer i n) ⟨some i,n / e.bytes⟩
  | copied : w.length = some n → Species.big w.view.element = Species.big e →
      Initialized e (.copy w) ⟨none,n⟩

theorem initialized_iff {e : Element} {a : Argument} {g : Geometry} :
    layout e a = some g ↔ Initialized e a g := by
  constructor
  · intro h
    cases a with
    | absent => cases h;exact .absent
    | count => cases h;exact .count
    | arrayLike => cases h;exact .arrayLike
    | iterable => cases h;exact .iterable
    | buffer i n =>
      by_cases ok : n % e.bytes = 0
      · rw [layout,ite_eq_left ok] at h
        cases h
        have div := Nat.div_add_mod n e.bytes
        rw [ok,Nat.add_zero,Nat.mul_comm] at div
        exact .attached ok div
      · rw [layout,ite_eq_right ok] at h
        cases h
    | copy w =>
      rw [layout] at h
      cases len : w.length with
      | none => rw [len] at h;cases h
      | some n =>
        rw [len] at h
        by_cases eq : Species.big w.view.element = Species.big e
        · rw [decide_eq_true eq] at h
          cases h;exact .copied len eq
        · rw [decide_eq_false eq] at h
          cases h
  · intro proof
    cases proof with
    | attached ok _ => rw [layout,ite_eq_left ok]
    | copied len eq => rw [layout,len,decide_eq_true eq];rfl
    | _ => rfl

variable {S : Type}

def Geometry.witness (g : Geometry) (e : Element) (i : ObjectId) : Witness :=
  ⟨i,⟨e,g.attach.getD (i+1),0,some g.count⟩,.live (g.count*e.bytes)⟩

theorem Geometry.live (g : Geometry) (e : Element) (i : ObjectId) :
    (g.witness e i).length = some g.count := by
  apply live_length
  exact ⟨Nat.zero_le _,by change 0 + _ ≤ _; rw [Nat.zero_add];exact Nat.le_refl _⟩

def Geometry.put (g : Geometry) (e : Element) (p : ObjectId) (t : Heap S) :
    Outcome S Witness :=
  let (i,h) := t.allocate (instanceObject p)
  let u := match g.attach with
    | some _ => h
    | none => (h.allocate {}).2
  (.normal (g.witness e i),u)

theorem Geometry.present (g : Geometry) (e : Element) (p : ObjectId) (t : Heap S) :
    (g.put e p t).2.node t.nodes.length = some (instanceObject p) := by
  have put := t.node_allocate (instanceObject p)
  cases g with
  | mk attach count =>
    cases attach with
    | some => exact put
    | none => exact Heap.allocate_preserves put {}

def finish (e : Element) (a : Argument) (p : ObjectId) (t : Heap S) :=
  (layout e a).map fun g => g.put e p t

def Finished (e : Element) (a : Argument) (p : ObjectId) (t : Heap S) (out : Outcome S Witness) :=
  ∃ g, Initialized e a g ∧ t.node t.nodes.length = none ∧
    out = g.put e p t ∧ out.2.node t.nodes.length = some (instanceObject p) ∧
    (g.witness e t.nodes.length).length = some g.count

theorem finished_iff {e a p} {t : Heap S} {out} :
    finish e a p t = some out ↔ Finished e a p t out := by
  constructor
  · intro hit
    rw [finish] at hit
    cases ok : layout e a with
    | none => rw [ok] at hit;cases hit
    | some g =>
      rw [ok] at hit
      cases hit
      exact ⟨g,initialized_iff.mp ok,t.allocate_fresh (instanceObject p),rfl,
        g.present _ _ _,g.live _ _⟩
  · rintro ⟨g,init,_,rfl,_⟩
    rw [finish,initialized_iff.mpr init];rfl

def run (op : Ops S) (e : Element) (fallback : Default) (target : Option ObjectId)
    (a : Argument) (h : Heap S) : Option (Outcome S Witness) :=
  match target with
  | none => some (.typeError,h)
  | some i => if a.accepts then after (ConstructorRealm.read op i fallback h) (finish e a)
    else none

def Constructs (op : Ops S) (e : Element) (fallback : Default) (i : ObjectId)
    (a : Argument) (h : Heap S) (out : Outcome S Witness) :=
  a.Prepared ∧ Follows (ConstructorRealm.Read op i fallback h) (Finished e a) out

variable {op : Ops S} {e : Element} {fallback : Default} {i : ObjectId}
  {a : Argument} {h : Heap S} {out : Outcome S Witness}

theorem run_iff :
    run op e fallback (some i) a h = some out ↔ Constructs op e fallback i a h out := by
  rw [run,Constructs,← prepared_iff]
  cases a.accepts with
  | false => exact ⟨(fun bad => by cases bad),(fun ⟨bad,_⟩ => by cases bad)⟩
  | true =>
    rw [ite_eq_left rfl,and_iff_right rfl]
    exact Outcome.after_iff (fun _ => ConstructorRealm.read_iff) fun _ _ => finished_iff

theorem no_target (op : Ops S) (e : Element) (f : Default) (a : Argument) (h : Heap S) :
    run op e f none a h = some (.typeError,h) := rfl

theorem interrupted {t x} (valid : a.Prepared)
    (read : Get op.calls h i ConstructorRealm.protoKey (.object i) op.fuel (.throwValue x,t)) :
    run op e fallback (some i) a h = some (.throwValue x,t) :=
  run_iff.mpr ⟨valid,.thrown (.thrown read)⟩

theorem unique {out'} (x : Constructs op e fallback i a h out)
    (y : Constructs op e fallback i a h out') : out = out' :=
  Option.some.inj ((run_iff.mpr x).symm.trans (run_iff.mpr y))

end JsProof.Objects.TypedArrays.Construction

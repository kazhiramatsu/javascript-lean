import Test262TemporalYearCreation

/-!
The options literal is allocated but is not an argument of from.
When present the leap-year array is allocated once. A lookup preserves
its receiver identity, its length and the entire heap. Only the chosen
arm of a conditional supplies the expected result.
-/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalYear
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open GeneratorMeta (key str)
open ArrayCallback (indexValue)
open ArrayCallback.Dense (base buffer)
open ArraySearch.Dense (request)

def options (r : Realm) : Object :=
  ({prototype := some r.objectProto} : Object).put (key "overflow") (.fresh (str "reject"))

def array (r : Realm) (xs : List Nat) := buffer (some r.arrayProto) (xs.map indexValue)

inductive Allocate (r : Realm) (w : World S) :
    Option (List Nat) → Option ObjectId → World S → Prop where
  | skip : Allocate r w none none w
  | table (xs : List Nat) : Allocate r w (some xs) (some w.heap.nodes.length)
      (w.push (array r xs) none)

inductive Ready (r : Realm) (w : World S) : Option (List Nat) → Option ObjectId → Prop where
  | skip : Ready r w none none
  | table {xs i} : Table w r.arrayProto i xs → Ready r w (some xs) (some i)

variable {S : Type} {w t : World S} {r : Realm} {p : Program}
  {xs : List Nat} {ref : Option ObjectId} {ys : Option (List Nat)}

theorem Ready.keep (h : Ready r w ys ref) (e : w.extendsHeap t) : Ready r t ys ref := by
  cases h with
  | skip => exact .skip
  | table node => exact .table (e.2 _ _ node).1

theorem allocate (r : Realm) (w : World S) (ys : Option (List Nat)) :
    ∃ ref t, Allocate r w ys ref t ∧ Ready r t ys ref ∧ w.extendsHeap t := by
  cases ys with
  | none => exact ⟨_,_,.skip,.skip,w.unchanged⟩
  | some xs =>
    obtain ⟨_,node,_,pres⟩ := World.push_state w (array r xs) none
    exact ⟨_,_,.table xs,.table node,pres⟩

def Search (r : Realm) (w : World S) (ref : Option ObjectId) (xs : List Nat)
    (y : Nat) (b : Bool) :=
  ∃ i, ref = some i ∧ ∀ call : Calls S,
    Get call w.heap i (key "includes") (.object i) 2 (.normal (.object r.includes),w.heap) ∧
    ArraySearch.invoke (base call) w.heap (request i (indexValue y)) xs.length =
      some (.normal (.primitive (.flag b)),w.heap)

theorem search (h : Live r p w) (here : Ready r w (some xs) ref)
    (ok : exactTable xs = true) {y : Nat} (hy : y ≤ 2^53) :
    Search r w ref xs y (listed xs y) := by
  cases here with
  | table node =>
    refine ⟨_,rfl,fun call => ⟨?_,includes call node ok hy⟩⟩
    obtain ⟨o,parent,slot⟩ := h.search
    have size : (xs.map indexValue).length ≤ Arrays.maxLength := by
      rw [List.length_map]
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    exact ArrayCallback.Dense.inherited call (by decide) (by decide) size node parent slot

inductive Evaluated (r : Realm) (w : World S) (ref : Option ObjectId) (y : Nat) :
    Expression → Answer → Prop where
  | literal {n} : n ≤ 2^53 → Evaluated r w ref y (.literal n) (.num n)
  | includes {xs b} : Search r w ref xs y b → Evaluated r w ref y (.includes xs) (.flag b)
  | yes {xs a b} : Search r w ref xs y true → a ≤ 2^53 →
      Evaluated r w ref y (.branch xs a b) (.num a)
  | no {xs a b} : Search r w ref xs y false → b ≤ 2^53 →
      Evaluated r w ref y (.branch xs a b) (.num b)

theorem evaluate {e : Expression} {y : Nat} (h : Live r p w)
    (here : Ready r w e.table ref) (ok : e.safe = true) (hy : y ≤ 2^53) :
    Evaluated r w ref y e (e.eval y) := by
  cases e with
  | literal n => exact .literal (of_decide_eq_true ok)
  | includes xs => exact .includes (search h here ok hy)
  | branch xs a b =>
    rw [Expression.safe,Bool.and_eq_true,decide_eq_true_eq] at ok
    have hit := search (xs := xs) h here ok.1 hy
    rw [Expression.eval]
    cases eq : listed xs y <;> rw [eq] at hit
    · exact .no hit ok.2.2
    · exact .yes hit ok.2.1

end JsProof.Test262.TemporalYear

import Test262IteratorLocateProbe

/-!
ECMA-262 2025 §§23.1.3.16–17 and 23.1.3.20. The optional offset is
truncated after reading a nonzero length. A success includes the
skipped prefix and the actual first match. Failure to find a match
requires the full search window to have been consumed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorLocate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial emitted)
open IteratorStable (Setup Rule Write Mutation Action Engine)
open ArraySearch (Method)
open KeyedTable.Read (take text word datum Reader)
open IteratorResize.Read (nat name)
open Assign (lengthKey indexKey)

open IteratorResizeCallback (cells)

def request (big : Bool) (m : Method) (v : Option Nat) (n : Option Number) :
    ArraySearch.Request :=
  ⟨m,.object owner,(v.map (emitted big)).getD .undef,n.map (fun x => .primitive (.number x))⟩

def after (m : Method) (len : Nat) (n : Option Number) :=
  ArraySearch.window m len (if len = 0 then none else n.map ArraySearch.truncate)

def selection (r : Region) (s : Buffer) (big : Bool) (m : Method)
    (v : Option Nat) (n : Option Number) : ArraySearch.Query State :=
  ⟨ops r s big,m,owner,(request big m v n).needle,after m (cells r s) n⟩

variable {r : Region} {s : Buffer} {e : Element} {le : Bool} {b : Block}
  {big : Bool} {m : Method} {v : Option Nat} {n : Option Number} {out : ArraySearch.Trail State}

theorem prepared (r : Region) (small : s.size ≤ 8) (big : Bool) (m : Method)
    (v : Option Nat) (n : Option Number) :
    ArraySearch.prepare (ops r s big) initial (request big m v n) =
      some (.normal (selection r s big m v n),initial) := by
  have room := Nat.le_trans (Nat.le_trans (bound r s) small)
    (show 8 ≤ ArraySearch.limit from by decide)
  rw [ArraySearch.captured (i:=owner) (u:=initial) (v:=initial) (t:=initial)
    (raw:=ArrayFrom.index (cells r s)) (len:=ArraySearch.truncate (.ofNat (cells r s)))
    rfl rfl rfl,ArraySearch.length_nat room,selection]
  cases cells r s <;> cases n <;> rfl

def search (r : Region) (s : Buffer) (big : Bool) (m : Method)
    (v : Option Nat) (n : Option Number) (d : Datum) : Bool :=
  match ArraySearch.run (ops r s big) initial (request big m v n) 8 with
  | some z => decide (z.result.map (ArraySearch.answer m) = .normal (.primitive d))
  | none => false

structure Found (q : ArraySearch.Query State) (out : ArraySearch.Trail State) (k : Nat) :
    Prop where
  first : ∃ prior stop x, ArraySearch.Prefix q initial 0 prior stop ∧ stop < q.window.count ∧
    k = q.window.index stop ∧ k < q.window.length ∧
    q.atPosition prior stop = some (.normal (some x),out.heap) ∧
    ArraySearch.equal q.method x q.needle = true

structure Searched (r : Region) (s : Buffer) (big : Bool) (m : Method)
    (v : Option Nat) (n : Option Number) (d : Datum) (z : ArraySearch.Trail State) : Prop where
  execution : ArraySearch.Searches (ops r s big) initial (request big m v n) z
  traversal : ArraySearch.Visits (selection r s big m v n) initial 0 z
  keys : z.keys = ArraySearch.schedule (after m (cells r s) n) 0 z.keys.length
  result : z.result.map (ArraySearch.answer m) = .normal (.primitive d)
  hit : ∀ k, z.result = .normal (some k) → Found (selection r s big m v n) z k
  miss : z.result = .normal none → ArraySearch.Prefix (selection r s big m v n)
    initial 0 z.heap (after m (cells r s) n).count

theorem searched {d : Datum} (small : s.size ≤ 8) (ok : search r s big m v n d = true) :
    ∃ z, Searched r s big m v n d z := by
  rw [search] at ok
  cases run : ArraySearch.run (ops r s big) initial (request big m v n) 8 with
  | none => rw [run] at ok;cases ok
  | some z =>
    rw [run] at ok
    have execution := (ArraySearch.run_iff.mp run).1
    have visit : ArraySearch.Visits (selection r s big m v n) initial 0 z := by
      cases execution with
      | typeError setup | thrown setup => rw [prepared _ small] at setup;cases setup
      | ready setup visits => rw [prepared _ small] at setup;cases setup;exact visits
    exact ⟨z,execution,visit,visit.schedule,of_decide_eq_true ok,
      fun _ hit => ⟨visit.first hit⟩,visit.miss⟩

theorem atPosition (access : Access r s e le b) (image : Image e le s b)
    (m : Method) (v : Option Nat) (n : Option Number) (h : Memory) {i : Nat}
    (active : i < (after m (cells r s) n).count) :
    let q := selection r s (format e).big m v n
    q.atPosition h i =
      some (.normal (slot m (IteratorResizeCallback.concrete r e le b (q.window.index i))),h) := by
  have within := ArraySearch.Window.within active
  rw [after,ArraySearch.window_length] at within
  have limit := Nat.le_trans (Nat.le_trans (bound r s) image.bound)
    (show 8 ≤ Arrays.maxLength from by decide)
  exact access.search h m _ (Nat.lt_of_lt_of_le within limit)
end JsProof.Test262.IteratorLocate

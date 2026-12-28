import Test262IteratorAtAccess

/-!
Replay a sequence of independent numeric arguments against one evolving
block. Each view supplies a fresh length witness, including zero for an
out-of-bounds fixed view. Element conversion follows the helper's Convert.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory emitted cells concrete normalize)
open IteratorStable (Setup Rule Write Mutation Action Engine)
open IteratorRegrow (Views)
open IteratorSearch (Edit start update argument)
open KeyedTable.Read (take datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)

def plain (r : Region) (e : Element) (le : Bool) (b : Block) : Context :=
  ⟨r,e,le,b,b,⟨0,.posZero⟩⟩

def observed (r : Region) (s : Buffer) (x : Number) : Datum :=
  match ArrayRange.index (cells r s) (ArraySearch.truncate x) with
  | none => .undef
  | some k => .number (.ofNat (s.cell (r.offset+k)))

def test (vs : Views) (s : Buffer) (q : Test) :=
  decide (observed (vs.get q.view) s q.relative = q.wanted)

structure Checked (vs : Views) (e : Element) (le : Bool)
    (s : Buffer) (b : Block) (q : Test) : Prop where
  stored : Image e le s b
  helper : ∀ derived n, IteratorLocate.helper e derived n = some (emitted (format e).big n)
  result : ∃ value, (plain (vs.get q.view) e le b).Executed (.primitive (.number q.relative))
    start value ∧ normalize value = some q.wanted

variable {r : Region} {e : Element} {le : Bool} {b : Block} {s : Buffer}
  {vs : Views} {q : Test} {x : Number}

theorem normalized (image : Image e le s b) :
    normalize ((plain r e le b).result start (cells r s) x) = some (observed r s x) := by
  unfold Context.result observed
  cases hit : ArrayRange.index (cells r s) (ArraySearch.truncate x) with
  | none => rfl
  | some k =>
    change normalize ((IteratorResizeCallback.concrete r e le b k).getD .undef) = _
    rw [IteratorResizeCallback.projected image,IteratorResizeCallback.atIndex,
      ite_eq_left (ArrayRange.index_lt hit)]
    exact IteratorResizeCallback.normalized ..

theorem inspected (image : Image e le s b) (ok : test vs s q = true) : Checked vs e le s b q := by
  let r := vs.get q.view
  let a := plain r e le b
  have len : a.size start = cells r s := IteratorResizeCallback.length_read image r
  have limit := Nat.le_trans (IteratorLocate.bound r s) image.bound
  have step := rechecked len limit (IteratorSearch.numeric a.edit start q.relative)
  refine ⟨image,IteratorLocate.helper_kind e,_,step,?_⟩
  rw [normalized image,of_decide_eq_true ok]

def engine (vs : Views) : Engine Test :=
  ⟨test vs,Checked vs,fun image ok => inspected image ok⟩

def run (p : Main) := p.passes (engine p.setup.views)

theorem completed {p : Main} (ok : run p = true) :
    IteratorStable.Executed p (engine p.setup.views) := IteratorStable.executes ok
end JsProof.Test262.IteratorAt

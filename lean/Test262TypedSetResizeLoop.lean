import Test262TypedSetResizeRules

/-!
SetTypedArrayFromArrayLike first checks the source count against the
saved target length. Reading a later source property may put the view
out of bounds. Conversion and the next Get still happen after a
successful but ignored Set.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region owner extent span written Fill)
open IteratorResizeCallback (cells)
open KeyedTable.Read (take text Reader)
open IteratorResize.Read (nat width loop)
open IteratorResizeCallback.Read (items compare)
open Assign (lengthKey indexKey)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion)
open DataViews (Bytes zeros)
open TypedArrays (SetRead)
open TypedArrays.Transfer (Phase Status Frame Context Ops Info)
open TypedArrays.Transfer (action Action choose branded inspect)
open TypedArrays.Species (big)
open ArraySearch (toLength truncate)

def move (p : Call) (i : Nat) (s : Buffer) :=
  write p.region i 1 (change p (some (i+1)) s)

def iterate (p : Call) : Nat → Nat → Buffer → Buffer
  | _,0,s => s
  | i,k+1,s => iterate p (i+1) k (move p i s)

def Call.limit (p : Call) := cells p.region (written 4)
def Call.rejected (p : Call) := decide (p.limit < p.count)
def Call.steps (p : Call) := if p.rejected then 0 else p.count

def Call.final (p : Call) :=
  iterate p 0 p.steps (change p none (written 4))

def Call.phase (p : Call) := if p.rejected then Phase.range else .result
def Call.status (p : Call) := if p.rejected then Status.rangeError else .normal

theorem truth (e : Element) :
    TypedArrayWrite.scalar (TypedArrayWrite.isBig e) (.flag true) =
      some (.normal (scalar e 1)) := by cases e <;> rfl

variable {p : Call} {e : Element} {le : Bool} {b : Block} {s : Buffer}
  {i left : Nat}

theorem walk (image : Image e le s b) (small : p.after ≤ 8) (room : i+left ≤ 8) :
    ∃ t, Runs p e le b i (.read owner 0 1 i left) t (i+left) .result .normal ∧
      Image e le (iterate p i left s) t := by
  induction left generalizing i s b with
  | zero => exact ⟨b,.next .jump .stop,image⟩
  | succ n ih =>
    have digit : i < 8 := Nat.lt_of_le_of_lt (Nat.le_add_right i n) room
    obtain ⟨t,read,resize,current⟩ := getIndex image small digit
    obtain ⟨u,store,after⟩ := save (r:=p.region) current
      (Nat.lt_trans digit (by decide : 8 < 10)) (by decide : 1 < 11) (truth e)
    have add : i + 1 + n = i + (n+1) := by rw [Nat.add_assoc,Nat.add_comm 1 n]
    obtain ⟨z,flow,last⟩ := ih after (by rw [add];exact room : i+1+n ≤ 8)
    refine ⟨z,?_,last⟩
    rw [add] at flow
    refine .next (q:=.put owner 0 1 i n (flag true)) (.get read ?_) ?_
    · rw [ite_eq_right (Arrays.indexKey_not_length (Nat.lt_trans digit (by decide)))]
      exact resize
    · refine .next ?_ flow
      rw [issue,action,Nat.zero_add]
      exact .put store

theorem execute (image : Image e le (written 4) b) (fit : p.region.endPos ≤ 4)
    (small : p.after ≤ 8) (room : p.count ≤ 8) :
    ∃ t, Runs p e le b 0 .start t p.steps p.phase p.status ∧ Image e le p.final t := by
  have measured : (p.region.record e b).length = some p.limit := by
    rw [IteratorResize.measured image,Call.limit,cells,Region.length,ite_eq_left
      (show p.region.endPos ≤ (written 4).size from fit)]
    rfl
  obtain ⟨t,get,resize,current⟩ := getLength image small
  by_cases high : p.limit < p.count
  · have bad : p.rejected = true := decide_eq_true high
    refine ⟨t,start measured room get resize ?_,?_⟩
    · rw [Call.steps,Call.phase,Call.status,bad,choose,ite_eq_left (show p.count+0 > (Info.mk p.limit (big e)).length from high)]
      exact .stop
    · rw [Call.final,Call.steps,bad];exact current
  · have yes : p.rejected = false := decide_eq_false high
    obtain ⟨z,flow,last⟩ := walk current small
      (by rw [Nat.zero_add];exact room : 0+p.count ≤ 8)
    refine ⟨z,start measured room get resize ?_,?_⟩
    · rw [Call.steps,Call.phase,Call.status,yes,choose,ite_eq_right (show ¬p.count+0 > (Info.mk p.limit (big e)).length from high)]
      rw [Nat.zero_add] at flow
      exact flow
    · rw [Call.final,Call.steps,yes];exact last
end JsProof.Test262.TypedSetResize

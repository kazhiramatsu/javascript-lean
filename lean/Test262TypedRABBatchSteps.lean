import Test262TypedRABBatchWrites

/-!
ECMA-262 (2025) §§23.2.3.9 and 23.2.3.25. A reversal captures
both values before placing either one. No HasProperty or deletion is
performed. A fill stores in increasing order on the given interval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBatch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorStable (Mutation Setup setCell)
open IteratorRegrow (Views)
open IteratorResizeEdit (Mode Context Job)
open KeyedTable.Read (Reader take)
open ForOf.Resize (scalar conversion load)

open IteratorResizeCallback (projected in_range concrete atIndex)
open IteratorResizeEdit (memory base put written fromValue)
open Assign (indexKey)

inductive Update where
  | put (index value : Nat)
  | swap (lower upper : Nat)

def reverseSteps (n : Nat) := (List.range (n/2)).map fun i => Update.swap i (n-i-1)
def fillSteps (a z v : Nat) := (List.range (z-a)).map fun i => Update.put (a+i) v

def advance (r : Region) (s : Buffer) : Update → Option Buffer
  | .put i v => write r s i v
  | .swap i j => do
    guard (decide (i < cells r s ∧ j < cells r s))
    let a := s.cell (r.offset+i)
    let b := s.cell (r.offset+j)
    let t ← write r s i b
    write r t j a

def perform (r : Region) (s : Buffer) : List Update → Option Buffer
  | [] => some s
  | op::ops => do perform r (← advance r s op) ops

inductive Performed (r : Region) (e : Element) (le : Bool) :
    Buffer → Block → Update → Buffer → Block → Prop where
  | put : Written r s e le b i x t c → Performed r e le s b (.put i x) t c
  | swap : ReadAt r s e le b i x → ReadAt r s e le b j y →
      Written r s e le b i y t c → Written r t e le c j x u d →
      Performed r e le s b (.swap i j) u d

inductive Updated (r : Region) (e : Element) (le : Bool) :
    Buffer → Block → List Update → Buffer → Block → Prop where
  | stop : Image e le s b → Updated r e le s b [] s b
  | next : Performed r e le s b a t c → Updated r e le t c rest u d →
      Updated r e le s b (a::rest) u d

variable {s t : Buffer} {r : Region} {e : Element} {le : Bool}
  {b d : Block} {a : Update} {ops : List Update}

theorem advanced (image : Image e le s b) (ok : advance r s a = some t) :
    ∃ d, Performed r e le s b a t d ∧ Image e le t d := by
  cases a with
  | put i x =>
    obtain ⟨c,first⟩ := written_at (r:=r) (i:=i) (x:=x) image ok
    exact ⟨c,.put first,first.stored⟩
  | swap i j =>
    rw [advance] at ok
    obtain ⟨_,bounds,ok⟩ := unpack ok
    obtain ⟨validI,validJ⟩ := of_decide_eq_true (guarded bounds)
    obtain ⟨middle,one,two⟩ := unpack ok
    obtain ⟨c,first⟩ := written_at image one
    obtain ⟨d,last⟩ := written_at first.stored two
    exact ⟨d,.swap (read image validI) (read image validJ) first last,last.stored⟩

theorem performed (image : Image e le s b) (ok : perform r s ops = some t) :
    ∃ d, Updated r e le s b ops t d ∧ Image e le t d := by
  induction ops generalizing s b with
  | nil => cases ok;exact ⟨b,.stop image,image⟩
  | cons a rest ih =>
    obtain ⟨_,head,tail⟩ := unpack ok
    obtain ⟨c,changed,after⟩ := advanced image head
    obtain ⟨d,more,last⟩ := ih after tail
    exact ⟨d,.next changed more,last⟩
end JsProof.Test262.TypedRABBatch

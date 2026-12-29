import Test262ArraySortResizeOrder
import Test262TypedSortResize

/-!
Borrowing Array.prototype.sort remains a normal call on an invalidated
view. The live getter projects length zero. No source or destination
index is visited and the empty sort returns the same object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResize.Read (nat width)
open KeyedTable.Read (take Reader Atom)
open ByteConversions (Column)
open IteratorResizeEdit (pack unpackCells transfer Packet)
open TypedArrayResize (format)
open TypedSortResize (full writes numbers observes)
open IteratorResizeCallback (emitted cells)
open Resizable (Block)
open TypedArrays.NatSort (scalar datum sign)
open TypedArrays.Order (Allowed Query)
open TypedSortResize (Command Context Order Piece Script)
open TypedArrays.NatSort (Grade sort)
open TypedSortResize (Writes)
open IteratorResizeEdit (memory)
open ArraySortBorrow (Captured ops request list)
open TypedArrays.NatSort (Sorted)

def invoke (c : Context) (r : Region) (s : Buffer) (how : Order) : Option Buffer := do
  guard (how.enabled c)
  let xs := list r s
  guard (xs.all (fun x => decide (x < 11)))
  writes r s 0 (sort (grade how) xs)

structure Invoked (c : Context) (r : Region) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (how : Order) (t : Buffer) (d : Block) : Prop where
  declared : how.enabled c = true
  entry : Captured r e le s b (callback how) (keys how) (list r s)
  values : ∃ ys, Sorted (format e).big (grade how) (list r s) ys (cmp (format e).big how) ∧
    Writes r e le 0 ys s b t d
  ordinary : ArraySort.Executes (ops r (format e).big (callback how) (keys how)) (memory s)
    (request (callback how)) (.normal (.object owner),memory t) (cells r s)

variable {c : Context} {r : Region} {s t : Buffer} {e : Element} {le : Bool} {b d : Block}
  {how : Order}

theorem invoked (image : Image e le s b) (ok : invoke c r s how = some t) :
    ∃ d, Invoked c r s e le b how t d ∧ Image e le t d := by
  obtain ⟨_,valid,ok⟩ := unpack ok
  obtain ⟨_,bounded,ok⟩ := unpack ok
  obtain ⟨d,wrote,after⟩ := TypedSortResize.put image ok
  have bound := guarded bounded
  rw [Values.checked_all] at bound
  have order := ordered (fun _ h => of_decide_eq_true (bound _ h)) (format e).big how
  have start := ArraySortBorrow.captured image r (callback how) (keys how)
  have outcome := executes start order wrote
  rw [list,TypedSortResize.column_length] at outcome
  exact ⟨d,⟨guarded valid,start,⟨_,order,wrote⟩,outcome⟩,after⟩

theorem outside (image : Image e le s b) (invalid : r.length s.size = none)
    (valid : how.enabled c = true) :
    ArraySort.Executes (ops r (format e).big (callback how) (keys how)) (memory s)
      (request (callback how)) (.normal (.object owner),memory s) 0 := by
  have empty := (ArraySortBorrow.outside image invalid).1
  have ok : invoke c r s how = some s := by rw [invoke,valid,empty];rfl
  obtain ⟨_,done,_⟩ := invoked image ok
  have result := done.ordinary
  rw [cells,invalid] at result
  exact result

def run (c : Context) (s : Buffer) (a : Command) : Option Buffer :=
  match a with
  | .sort x how false => invoke c (c.setup.views.get x) s how
  | .sort _ _ true => none
  | _ => a.run c s

def Runs (c : Context) (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (t : Buffer) (d : Block) (a : Command) : Prop :=
  match a with
  | .sort x how false => Invoked c (c.setup.views.get x) s e le b how t d
  | .sort _ _ true => False
  | _ => a.Runs c s e le b t d

def step (c : Context) (s : Packet) (a : Command) : Option Packet := do
  return pack (← run c (unpackCells s) a)

structure Transition (c : Context) (e : Element) (le : Bool) (s : Packet) (a : Command)
    (b : Block) (t : Packet) (d : Block) : Prop where
  action : ∃ raw, Runs c (unpackCells s) e le b raw d a ∧ t = pack raw
  stored : Image e le (unpackCells t) d

theorem runs {a : Command} (image : Image e le s b) (ok : run c s a = some t) :
    ∃ d, Runs c s e le b t d a ∧ Image e le t d := by
  cases a with
  | seed => exact TypedSortResize.runs (a:=.seed) (c:=c) image ok
  | resize i => exact TypedSortResize.runs (a:=.resize i) (c:=c) image ok
  | check xs => exact TypedSortResize.runs (a:=.check xs) (c:=c) image ok
  | sort x how caught =>
    cases caught with
    | true => cases ok
    | false => exact invoked (c:=c) (r:=c.setup.views.get x) (how:=how) image ok

theorem transition {a : Command} {xs ys : Packet} (image : Image e le (unpackCells xs) b)
    (ok : step c xs a = some ys) :
    ∃ d, Transition c e le xs a b ys d := by
  obtain ⟨u,done,ok⟩ := unpack ok
  cases ok
  obtain ⟨d,ran,after⟩ := runs (c:=c) (a:=a) image done
  exact ⟨d,⟨u,ran,rfl⟩,transfer after⟩
end JsProof.Test262.ArraySortResize

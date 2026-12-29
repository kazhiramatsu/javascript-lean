import Test262TypedSortResizeWriter
import Test262TypedSortResizeSort
import Test262IteratorResizeEditCompare

/-!
No callback or host effect intervenes in ToNumbers. Its independent
full-view observations convert every element through Number, including
BigInt elements, while sharing the same packet after each mutation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedArrays.NatSort (Grade scalar)
open IteratorResizeCallback (emitted cells concrete projected)
open Resizable (Block)
open IteratorResizeEdit (pack unpackCells transfer Packet)

def numbers (s : Buffer) := (column full s 0 s.size).map (fun n => Datum.number (.ofNat n))

theorem observes {s : Buffer} {b e le} (image : Image e le s b) :
    IteratorResizeEdit.Equal full e le b (numbers s) := by
  have size := IteratorResizeCallback.length_read image full
  have count : cells full s = s.size := by rw [cells,full_length];rfl
  refine ⟨?_,?_⟩
  · rw [size,count,numbers,List.length_map,column_length]
  · suffices ∀ i n, i+n ≤ cells full s →
        IteratorResizeEdit.Compared full e le b i
          ((column full s i n).map (fun x => Datum.number (.ofNat x))) from
      this 0 _ (by rw [count,Nat.zero_add];exact Nat.le_refl _)
    intro i n enough
    induction n generalizing i with
    | zero => exact .done
    | succ n ih =>
      have shifted : i+1+n ≤ cells full s := by rw [Nat.add_right_comm];exact enough
      have lt : i < cells full s := Nat.le_trans (Nat.le_add_right _ _) shifted
      rw [column,List.map_cons]
      refine .step ?_ (IteratorResizeCallback.normalized (format e).big _) (ih _ shifted)
      rw [projected image,IteratorResizeCallback.atIndex,ite_eq_left lt]

def Command.run (c : Context) (s : Buffer) : Command → Option Buffer
  | .resize n => do guard (decide (n ≤ 8)); return s.after n
  | .seed => populate c.twice s
  | .sort x how caught => invoke c (c.setup.views.get x) s how caught
  | .check xs => do guard (decide (numbers s = xs)); return s

def Command.Runs (c : Context) (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (t : Buffer) (d : Block) : Command → Prop
  | .resize n => IteratorStable.Changed e le s b (.resize n) d ∧ t = s.after n
  | .seed => Seeded c.twice e le 0 s b t d
  | .sort x how caught => Invoked c (c.setup.views.get x) s e le b how caught t d
  | .check xs => IteratorResizeEdit.Equal full e le b xs ∧ t = s ∧ d = b

def step (c : Context) (s : Packet) (a : Command) : Option Packet := do
  return pack (← a.run c (unpackCells s))

structure Transition (c : Context) (e : Element) (le : Bool) (s : Packet) (a : Command)
    (b : Block) (t : Packet) (d : Block) : Prop where
  action : ∃ raw, a.Runs c (unpackCells s) e le b raw d ∧ t = pack raw
  stored : Image e le (unpackCells t) d

variable {b : Block} {e : Element} {le : Bool} {a : Command} {c : Context}

theorem runs {s t : Buffer} (image : Image e le s b)
    (ok : a.run c s = some t) :
    ∃ d, a.Runs c s e le b t d ∧ Image e le t d := by
  cases a with
  | seed => exact populated image ok
  | sort x how caught => exact invoked image ok
  | resize n =>
    obtain ⟨_,yes,done⟩ := unpack ok
    cases done
    obtain ⟨d,change,after⟩ := IteratorStable.change (m:=.resize n) image (guarded yes)
    exact ⟨d,⟨change,rfl⟩,after⟩
  | check xs =>
    obtain ⟨_,yes,done⟩ := unpack ok
    cases done
    cases of_decide_eq_true (guarded yes)
    exact ⟨b,⟨observes image,rfl,rfl⟩,image⟩

theorem transition {xs ys : Packet} (image : Image e le (unpackCells xs) b)
    (ok : step c xs a = some ys) :
    ∃ d, Transition c e le xs a b ys d := by
  obtain ⟨u,done,ok⟩ := unpack ok
  cases ok
  obtain ⟨d,ran,after⟩ := runs (c:=c) (a:=a) image done
  exact ⟨d,⟨u,ran,rfl⟩,transfer after⟩
end JsProof.Test262.TypedSortResize

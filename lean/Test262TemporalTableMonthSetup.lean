import Test262TemporalTableLiteral
import Test262TemporalTableMonths

/-!
Each row initializer allocates its dense array at the next fresh index.
Installation of a property follows that allocation and precedes the next
row. The association between a name and the new array survives later rows.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TemporalTable.Months
open Objects Objects.Temporal
open TemporalMonth (Row Realm array cells factory)
open Enumerate.Indexed (Earlier increasing)
open Literal (atTable add)
open ArrayCallback (indexValue)

structure Linked where
  row : Row
  ref : ObjectId

def Linked.key (x : Linked) := x.row.year
def Linked.val (x : Linked) := Objects.Value.object x.ref

def link : Nat → List Row → List Linked
  | _,[] => []
  | n,row :: rest => ⟨row,n⟩ :: link (n+1) rest

theorem count (n : Nat) (xs : List Row) : (link n xs).length = xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons _ _ ih => rw [link,List.length_cons,ih,List.length_cons]

theorem order (n lo : Nat) (xs : List Row) :
    increasing Linked.key lo (link n xs) = increasing Row.year lo xs := by
  induction xs generalizing n lo with
  | nil => rfl
  | cons _ _ ih => rw [link,increasing,ih,increasing]; rfl

def Init (r : Realm) (a : Linked) (h t : Heap S) :=
  Enumerate.create (factory r) h (a.row.cells.map indexValue) = some (a.ref,t)

variable {S : Type} {r : Realm} {w : World S} {x : Months}

def startIndex (w : World S) (os : List Object) :=
  w.heap.nodes.length + 1 + os.length

theorem nextIndex (w : World S) (r : Realm) (done : List Linked) (os : List Object) :
    (atTable r w Linked.key Linked.val done os).heap.nodes.length = startIndex w os := by
  rw [atTable,Literal.heap]
  change ((w.heap.nodes ++ [_]) ++ os).length = _
  rw [List.length_append,List.length_append]; rfl

theorem build (w : World S) (r : Realm) (xs : List Row) (os : List Object)
    (done : List Linked) {lo : Nat} (earlier : Earlier Linked.key lo done)
    (inc : increasing Row.year lo xs = true) (fits : ∀ row ∈ xs, row.fits) :
    let tail := link (startIndex w os) xs
    Literal.Fields (Init r) w.heap.nodes.length Linked.key Linked.val tail
      (atTable r w Linked.key Linked.val done os).heap
      (atTable r w Linked.key Linked.val (done ++ tail) (os ++ xs.map (cells r))).heap := by
  induction xs generalizing os done lo with
  | nil => simp only [link,List.append_nil,List.map_nil]; exact .done
  | cons a xs ih =>
    rw [increasing,Bool.and_eq_true,decide_eq_true_eq] at inc
    let b := Linked.mk a (startIndex w os)
    let o := cells r a
    let t := atTable r w Linked.key Linked.val done os
    have first : Init r b t.heap (atTable r w Linked.key Linked.val done (os ++ [o])).heap := by
      have h := array r t (fits a (.head _))
      rw [show t.heap.nodes.length = b.ref from nextIndex w r done os] at h
      rw [atTable,Literal.snoc]
      exact h
    have step := Literal.install (x:=b) r w Linked.val (os ++ [o]) earlier inc.1.1 inc.1.2
    have rest := ih (os ++ [o]) (done ++ [b]) (earlier.step (x:=b) inc.1.1)
      inc.2 (fun row mem => fits row (.tail _ mem))
    have eq : startIndex w (os ++ [o]) = startIndex w os + 1 := by
      simp [startIndex,Nat.add_assoc]
    dsimp only at rest ⊢
    rw [eq,List.append_assoc,List.append_assoc] at rest
    exact .step first step rest

theorem ready (r : Realm) (w : World S) (xs : List Row)
    (mem : ∀ row ∈ xs, row ∈ x.rows) :
    ∀ a ∈ link w.heap.nodes.length xs,
      Ready r x (add w (xs.map (cells r)))
        (Enumerate.Indexed.decimal a.key,a.val) := by
  induction xs generalizing w with
  | nil => intro a bad; contradiction
  | cons a xs ih =>
    intro y hy
    let u := w.push (cells r a) none
    rcases List.mem_cons.mp hy with rfl | later
    · refine ⟨a,mem a (.head _),_,rfl,?_⟩
      exact ((Literal.keep u (xs.map (cells r))).2 _ _ (w.heap.node_allocate _)).1
    have len : u.heap.nodes.length = w.heap.nodes.length+1 := by
      change (w.heap.nodes ++ [cells r a]).length = _
      rw [List.length_append]; rfl
    apply ih u (fun row m => mem row (.tail _ m)) y
    rw [len]
    exact later

end JsProof.Test262.TemporalTable.Months

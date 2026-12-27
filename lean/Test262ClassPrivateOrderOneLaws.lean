import Test262ClassPrivateOrderSingle

/-!
Every singleton case reaches a wrong-brand write. The data access
cannot itself manufacture the matching exception. Array iteration
closes using a real Get of return and preserves the original throw.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment (Actions Executes)
open Objects.Assignment

def Pattern.item (n : Nat) : Pattern → V
  | .enumerate => str "a"
  | _ => num n

theorem data_read {id : ObjectId} {o : Object} {k : Key} {v : V}
    {b e c : Bool} {h : World} (size : 0 < h.nodes.length)
    (node : h.node id = some o) (own : o.own k = some (.data v b e c)) :
    get inert h id k (.object id) h.nodes.length = some (.normal v,h) := by
  cases n : h.nodes.length with
  | zero => rw [n] at size;cases size
  | succ => exact get_iff.mp ⟨_,.own node own,.data⟩

theorem live (h : World) (o : Object) : 0 < (h.allocate o).2.nodes.length := by
  change 0 < (h.nodes ++ [o]).length
  rw [List.length_append]
  exact Nat.zero_lt_succ _

theorem first (h : World) (n : Nat) :
    let c := arrayCursor [num n] h
    arrayHead c.source c.heap = some (.normal (num n),c.heap) := by
  let obj := array [num n]
  let prior := (h.allocate obj).2
  have found := Heap.allocate_preserves (h.node_allocate obj) ({} : Object)
  have length := data_read (v := num 1) (k := Assign.lengthKey)
    (b := true) (e := false) (c := false) (live prior {}) found rfl
  have value := data_read (v := num n) (k := Assign.indexKey 0)
    (b := true) (e := true) (c := true) (live prior {}) found rfl
  refine repack length ?_
  exact repack (by rw [decide_eq_true (Eq.refl _)];rfl) value

theorem fetched (p : Pattern) (h : World) (n : Nat) :
    let c := p.prepare n h
    p.fetch c.source c.heap = some (.normal (p.item n),c.heap) := by
  cases p with
  | iterate | element => exact first h n
  | property =>
    exact data_read (k := key "a") (b := true) (e := true) (c := true) (v := num n)
      (live h (one n)) (h.node_allocate _) rfl
  | enumerate =>
    refine repack (h.node_allocate (one n)) ?_
    rfl

theorem live_close (h : World) (xs : List V) :
    let c := arrayCursor xs h
    Closed c.iterator c.heap (.typeError,c.heap) := by
  let prior := (h.allocate (array xs)).2
  have node := prior.node_allocate ({} : Object)
  have active := live prior {}
  change Closing.Closed closing (prior.allocate {}).2 prior.nodes.length .typeError (Objects.Completion.typeError,(prior.allocate {}).2)
  generalize (prior.allocate {}).2 = t at node active ⊢
  have missing : Get closing.call t prior.nodes.length Closing.returnKey
      (.object prior.nodes.length) t.nodes.length (.normal .undef,t) := by
    cases n : t.nodes.length with
    | zero => rw [n] at active;cases active
    | succ => exact ⟨none,.missing node rfl rfl,.absent⟩
  exact ⟨_,missing,rfl⟩

theorem single_missing (p : Pattern) (n : Nat) {a : Address} {h : World}
    (absent : Classes.findSlot h a = none) :
    single p n a h = some (.typeError,(p.prepare n h).heap) := by
  have empty : Classes.findSlot (p.prepare n h).heap a = none := by cases p <;> exact absent
  refine single_iff.mpr ⟨_,perform_iff.mp (perform_absent (fetched p h n) empty),?_⟩
  cases p with
  | iterate | element => exact live_close h [num n]
  | property | enumerate => rfl
end JsProof.Test262.ClassPrivateOrder

import Test262ArrayLocaleElementsArgsModel
import ObjectArrayLiteralIterator

/-!
Materialize the table and its nested argument arrays. The iterator
proof runs on the same allocated objects. Its output order and length
match each row, preserving repeated references to the sentinel object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleElements
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Args
open ProtoRealm.Read (take Reader)
open JsProof.Test262.Runtime (Lexeme)
open GeneratorMeta (ascii)

open Iteration

def references (k : Nat) : List Row → List V
  | [] => []
  | _::rs => .object k :: references (k+2) rs

def object (k : Nat) (r : Row) : Object :=
  {properties := [(key "label",.fresh (.primitive (.text r.label))),
    (key "args",.fresh (.object (k+1)))]}

def storage (k : Nat) : List Row → List Object
  | [] => []
  | r::rs => object k r :: ArrayJoin.Dense.array id r.actual :: storage (k+2) rs

def base (rs : List Row) := [{},{},sentinel,{},ArrayJoin.Dense.array id (references 5 rs)]

def table (rs : List Row) : Heap Unit := ⟨base rs ++ storage 5 rs,()⟩

def Collected (h : Heap Unit) (a : Nat) (vs : List V) :=
  ∃ z, Indexed.Collected (Indexed.plain ⟨0,1⟩) (Indexed.start h a .value) vs z ∧
    z.heap.node a = some (ArrayJoin.Dense.array id vs) ∧ z.cursor.source = none

structure Entry (h : Heap Unit) (k : Nat) (r : Row) : Prop where
  record : h.node k = some (object k r)
  label : (object k r).own (key "label") = some (.fresh (.primitive (.text r.label)))
  args : (object k r).own (key "args") = some (.fresh (.object (k+1)))
  extra : (object k r).own (key "expectedArgs") = none
  array : h.node (k+1) = some (ArrayJoin.Dense.array id r.actual)
  spread : Collected h (k+1) r.actual

inductive Entries (h : Heap Unit) : Nat → List Row → Prop where
  | nil : Entries h k []
  | cons : Entry h k r → Entries h (k+2) rs → Entries h k (r::rs)

def bounded : List Row → Bool
  | [] => true
  | x::xs => decide (x.actual.length ≤ Arrays.maxLength) && bounded xs

def verify (p : Program) := decide (0 < p.rows.length ∧ p.rows.length ≤ Arrays.maxLength) && bounded p.rows

theorem visible (pre : List Object) (o : Object) (rest : List Object) :
    (Heap.mk (pre ++ o::rest) ()).node pre.length = some o := by
  induction pre with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem installed {rs : List Row} (bounds : bounded rs = true) (pre : List Object) {k : Nat}
    (eq : k = pre.length) : Entries ⟨pre ++ storage k rs,()⟩ k rs := by
  induction rs generalizing pre k with
  | nil => exact .nil
  | cons r rs ih =>
    rw [bounded,Bool.and_eq_true,decide_eq_true_eq] at bounds
    subst k
    let first := object pre.length r
    let second := ArrayJoin.Dense.array id r.actual
    have arg := visible (pre ++ [first]) second (storage (pre.length+2) rs)
    rw [List.length_append,List.append_assoc] at arg
    refine .cons ⟨visible pre first _,rfl,rfl,rfl,arg,Indexed.Literal.dense _ arg bounds.1⟩ ?_
    have tail := ih bounds.2 (pre ++ [first,second]) (k:=pre.length+2)
      (by rw [List.length_append];rfl)
    rw [List.append_assoc] at tail
    exact tail

theorem references_length (k : Nat) (rs : List Row) : (references k rs).length = rs.length := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih => exact congrArg Nat.succ (ih _)

theorem iterated {p : Program} (ok : verify p = true) :
    Collected (table p.rows) 4 (references 5 p.rows) ∧ Entries (table p.rows) 5 p.rows := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨Indexed.Literal.dense _ rfl ?_,installed ok.2 (base p.rows) rfl⟩
  rw [references_length]
  exact ok.1.2
end Args
end JsProof.Test262.ArrayLocaleElements

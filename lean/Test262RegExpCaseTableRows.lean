import ObjectIteratorBindTriple
import Test262RegExpCaseProbe

/-! Each row has a distinct identity in a dense array of arrays.
Collect the outer iterator and relate the references in order to
the original own row data. No callback can alter the source. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpCaseTable
open Objects
open Values (Text)
open Iteration
open Iteration.BindTriple (Triple ops layout)
open RegExpCaseProbe (Site)
open TypedArrayBrands (Tokens Reader)

structure Row where
  first : Nat
  second : Nat
  third : Nat
  deriving Repr, Lean.ToExpr

def text (n : Nat) := Objects.Value.primitive (.text [n])

def Row.items (r : Row) : Triple := ⟨text r.first,text r.second,text r.third⟩

def refs : List Row → Nat → List Objects.Value
  | [],_ => []
  | _ :: rows,n => .object n :: refs rows (n+1)

def data (rows : List Row) := (refs rows 3).map some
def table (rows : List Row) := Arrays.build (some layout.array) (data rows).length (data rows)
def objects (rows : List Row) : Heap Unit := ⟨rows.map (fun r => r.items.array),()⟩

def source (rows : List Row) :=
  let nodes := {} :: Arrays.build (some 0) 0 [] :: table rows :: (objects rows).nodes
  Indexed.start ⟨nodes,()⟩ 2 .value

def lookup {α : Type} : List α → Nat → Option α
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,n+1 => lookup xs n

theorem identity (rows : List Row) (k base : Nat) (ok : lookup rows k = some r) :
    lookup (refs rows base) k = some (.object (base+k)) ∧ (objects rows).node k = some r.items.array := by
  induction rows generalizing k base with
  | nil => cases k <;> cases ok
  | cons q qs ih =>
    cases k with
    | zero =>
      have eq : q = r := Option.some.inj ok
      subst q
      exact ⟨rfl,rfl⟩
    | succ k =>
      obtain ⟨label,node⟩ := ih k (base+1) ok
      rw [Nat.succ_add] at label
      exact ⟨label,node⟩

def outer (rows : List Row) : Bool := Id.run do
  let some (vals,last) := Indexed.collect ops 33 (source rows) | return false
  return decide ((data rows).length ≤ Arrays.maxLength ∧
    vals = refs rows 3 ∧ last.cursor.source = none)

structure Traversed (rows : List Row) : Prop where
  literal : Arrays.literal (some layout.array) (data rows) = some (table rows)
  actual : ∃ last, Indexed.Collected ops (source rows) (refs rows 3) last ∧
    last.cursor.source = none
  elements : ∀ k r, lookup rows k = some r →
    lookup (refs rows 3) k = some (.object (3+k)) ∧
    (source rows).heap.node (3+k) = some r.items.array ∧ r.items.Bound

theorem traversed (ok : outer rows = true) : Traversed rows := by
  unfold outer at ok
  cases run : Indexed.collect ops 33 (source rows) with
  | none => rw [run] at ok; cases ok
  | some result =>
    obtain ⟨vals,last⟩ := result
    rw [run] at ok
    obtain ⟨small,eq,done⟩ := of_decide_eq_true ok
    subst vals
    refine ⟨ite_eq_left small,⟨last,(Indexed.collect_iff.mp run).1,done⟩,?_⟩
    intro k r found
    obtain ⟨id,node⟩ := identity rows k 3 found
    refine ⟨id,?_,Iteration.BindTriple.bound _⟩
    rw [Nat.add_comm]
    exact node

end JsProof.Test262.RegExpCaseTable

import ObjectIntlSubclassEntry
import ObjectIntlSegments
import ObjectIteratorResult

/-!
For any stable partition into nonempty pieces, iterate over actual
segment records. Read the mapped segment field only after consuming
the final done result. Each allocation preserves all earlier objects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subclass
open Options (ascii field)
open Options.Record (string)
open Values (Text)

def hello := ascii "Hello"
def part (atIndex : Nat) (x : Text) :=
  ((({prototype:=some 0} : Object).put (field "segment") (.fresh (string x))).put
    (field "index") (.fresh (.primitive (.number (.ofNat atIndex))))).put
    (field "input") (.fresh (string hello))

def Keeps (h t : Memory) := ∀ i o, h.node i = some o → t.node i = some o

inductive Project (h : Memory) : List Value → List Text → Prop
  | done : Project h [] []
  | next : (∀ call, Get call h i (field "segment") (.object i) 1 (.normal (string x),h)) →
    Project h is xs → Project h (.object i :: is) (x::xs)

theorem count {h : Memory} {is xs} (p : Project h is xs) : is.length = xs.length := by
  induction p with
  | done => rfl
  | next _ _ ih => rw [List.length_cons,List.length_cons,ih]

inductive Collect : Memory → Nat → List Text → List Value → Memory → Prop
  | stop : IteratorResult.Created h 0 .undef true i t → Collect h offset [] [] t
  | more : h.allocate (part offset x) = (i,t) →
      IteratorResult.Created t 0 (.object i) false j u →
      Collect u (offset+x.length) xs values out →
      Collect h offset (x::xs) (.object i :: values) out

theorem drain (h : Memory) (offset : Nat) (pieces : List Text) :
    ∃ values out, Collect h offset pieces values out ∧
      Project out values pieces ∧ Keeps h out := by
  induction pieces generalizing h offset with
  | nil =>
    have stop := IteratorResult.created h 0 .undef true
    exact ⟨[],_,.stop stop,.done,stop.2.2.1⟩
  | cons x xs ih =>
    let t := (h.allocate (part offset x)).2
    let next := IteratorResult.create t 0 (.object h.nodes.length) false
    have push := IteratorResult.created t 0 (.object h.nodes.length) false
    obtain ⟨values,out,loop,reads,prior⟩ := ih next.2 (offset+x.length)
    have node : t.node h.nodes.length = some (part offset x) := h.node_allocate _
    have result := prior _ _ (push.2.2.1 _ _ node)
    refine ⟨_,out,.more rfl push loop,.next ?_ reads,?_⟩
    · intro call
      exact ⟨some ⟨_,.fresh (string x)⟩,.own result rfl,.data⟩
    · intro i o seen
      exact prior i o (push.2.2.1 i o (Heap.allocate_preserves seen _))

structure Partition where
  parts : List Text
  complete : parts.flatten = hello
  advances : ∀ s ∈ parts, s ≠ []

theorem capacity (p : Partition) : p.parts.length ≤ Arrays.maxLength := by
  have size (xs : List Text) (positive : ∀ x ∈ xs, x ≠ []) : xs.length ≤ xs.flatten.length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      have active := positive x (.head _)
      have left := ih (fun y h => positive y (.tail _ h))
      rw [List.flatten_cons,List.length_append,List.length_cons,Nat.add_comm xs.length]
      exact Nat.add_le_add (List.length_pos_iff.mpr active) left
  have bound := size p.parts p.advances
  rw [p.complete] at bound
  exact Nat.le_trans bound (by decide)

theorem arrayResult {xs : List Value} (small : xs.length ≤ Arrays.maxLength) (proto : ObjectId) :
    Arrays.literal (some proto) (xs.map some) =
      some (ArrayCallback.Dense.buffer (some proto) xs) := by
  rw [Arrays.literal,List.length_map,ite_eq_left small]
  rfl

structure Spread (h : Memory) (p : Partition) : Prop where
  collects : ∃ values out, Collect h 0 p.parts values out ∧ Keeps h out ∧
    Project out values p.parts ∧
    ∀ proto, Arrays.literal (some proto) (values.map some) =
      some (ArrayCallback.Dense.buffer (some proto) values)
  observed : ∀ proto, Arrays.literal (some proto) ((p.parts.map string).map some) =
    some (ArrayCallback.Dense.buffer (some proto) (p.parts.map string))

theorem spread (h : Memory) (p : Partition) : Spread h p := by
  obtain ⟨values,out,taken,read,keep⟩ := drain h 0 p.parts
  exact ⟨⟨values,out,taken,keep,read,arrayResult (by rw [count read]; exact capacity p)⟩,
    arrayResult (by rw [List.length_map]; exact capacity p)⟩

end JsProof.Objects.Intl.Subclass

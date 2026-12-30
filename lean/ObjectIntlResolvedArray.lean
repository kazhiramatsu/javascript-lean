import ObjectIntlResolvedList

/-!
Whatever locales the host supports, requesting the same resolution
one or more times leaves a single candidate, then at most one match.
Empty arrays and fresh options are allocated independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ResolvedRequest
open Values (Text)
open Canonical (Tags output)
open Filter (Choice Match Memory)
open Locales (text)

structure Resolution where
  tag : Text
  name : Text
  normalize : Normalize
  input : Strings.allowed tag = true
  translated : normalize tag = some name
  validName : Strings.allowed name = true

def Resolution.request (d : Resolution) (n : Nat) := List.replicate (n+1) d.tag
def Resolution.home (d : Resolution) (h : Memory) (n : Nat) :=
  (h.allocate (output 5 (d.request n))).2
def Resolution.subset (d : Resolution) (c : Choice) (matchFn : Match) :=
  Filter.filter matchFn c.name [d.name]

theorem Resolution.values (d : Resolution) (n : Nat) :
    ∀ s ∈ d.request n, Strings.allowed s = true := by
  intro s mem
  have same : s = d.tag := by
    have auxiliary : ∀ k, s ∈ List.replicate k d.tag → s = d.tag := by
      intro k
      induction k with
      | zero => intro hit; cases hit
      | succ k ih =>
        rw [List.replicate_succ]
        intro hit
        cases hit with
        | head => rfl
        | tail _ rest => exact ih rest
    exact auxiliary (n+1) mem
  rw [same]
  exact d.input

theorem Resolution.options (d : Resolution) (n : Nat) (h : Memory) (c : Choice) :
    (c.caller (d.home h n)).node h.nodes.length = some (output 5 (d.request n)) := by
  have node := Heap.node_allocate h (output 5 (d.request n))
  cases c with
  | absent => exact node
  | lookup | fit => exact Heap.allocate_preserves node _

theorem Resolution.limit (d : Resolution) (c : Choice) (m : Match) :
    d.subset c m = [] ∨ d.subset c m = [d.name] := by
  rw [Resolution.subset,Filter.filter,List.filter_cons]
  split
  · exact .inr rfl
  · exact .inl rfl

structure Response (d : Resolution) (n : Nat) (h : Memory) (c : Choice) (m : Match) : Prop where
  literal : Arrays.literal (some 5) (((d.request n).map text).map some) =
    some (output 5 (d.request n))
  request : (c.caller (d.home h n)).node h.nodes.length = some (output 5 (d.request n))
  read : ∀ call ops, Traversed d.normalize call ops (c.caller (d.home h n))
    h.nodes.length (d.request n) [d.name]
  collected : collect d.normalize [] (d.request n) = some [d.name]
  concrete : Canonical.canonical d.tag = some d.name →
    ∀ call ops, Canonical.collectInput (Canonical.plain call ops 5 2)
      (c.caller (d.home h n)) (.object h.nodes.length) =
      some (.normal [d.name],c.caller (d.home h n))
  filtered : Filter.Applied (d.home h n) c [d.name] m
  limit : d.subset c m = [] ∨ d.subset c m = [d.name]

theorem response (d : Resolution) {n} (small : n+1 ≤ Arrays.maxLength)
    (h : Memory) (c : Choice) (m : Match) : Response d n h c m := by
  have bound : (d.request n).length ≤ Arrays.maxLength := by
    rw [Resolution.request,List.length_replicate]; exact small
  have got := d.options n h c
  have written := repeated d.translated n
  refine ⟨?_,got,fun call ops => traversed (raw:=d.request n) call ops got bound written
    (d.values n),written,?_,Filter.applied _ _ _ (by change 1 ≤ Arrays.maxLength;decide),
    d.limit c m⟩
  · rw [Arrays.literal,List.length_map,List.length_map,ite_eq_left bound,Canonical.output,
      ArrayCallback.Dense.buffer,List.length_map]
  · intro exactTag call strings
    have known := repeated exactTag n
    rw [specialize] at known
    exact Canonical.dense (raw:=d.request n) (proto:=some 5) call strings got bound known

end JsProof.Objects.Intl.ResolvedRequest

import ObjectIntlSupportedAll

/-!
A string locale goes through the priority list's temporary singleton
array. A dense Array literal is already a priority list input. In the
supported fragment a primitive argument always has omitted options,
so both paths allocate the entries before reading any option.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SupportedAll
open Values (Text)
open Filter (Choice Match Memory)
open Canonical (Tags output normal)
open ResolvedRequest (Normalize collect Traversed traversed)
open Locales (text)

def temporary (h : Memory) (xs : Tags) := (h.allocate (output 5 xs)).2
def done (h : Memory) (c : Choice) (xs : Tags) := c.ready (temporary h xs)
def result (h : Memory) (c : Choice) (xs : Tags) := (normal 5 (done h c xs) xs).2

structure Request (xs : Tags) : Prop where
  small : xs.length ≤ Arrays.maxLength
  distinct : xs.Nodup
  valid : ∀ t ∈ xs, Strings.allowed t = true

structure Answer (h : Memory) (f : Normalize) (m : Match) (c : Choice) (xs : Tags) : Prop where
  literal : Arrays.literal (some 5) ((xs.map text).map some) = some (output 5 xs)
  node : (c.caller (temporary h xs)).node h.nodes.length = some (output 5 xs)
  reads : ∀ call ops, Traversed f call ops (c.caller (temporary h xs)) h.nodes.length xs xs
  order : collect f [] xs = some xs
  concrete : Canonical.collect [] xs = some xs → ∀ call ops,
    Canonical.collectInput (Canonical.plain call ops 5 2) (c.caller (temporary h xs))
      (.object h.nodes.length) = some (.normal xs,c.caller (temporary h xs))
  singleton : ∀ t, xs = [t] → Canonical.collect [] [t] = some [t] → ∀ call ops,
    Canonical.collectInput (Canonical.plain call ops 5 2) h (text t) =
      some (.normal [t],temporary h xs)
  applied : Filter.Applied (temporary h xs) c xs m
  returns : Filter.applyFilter .plain (c.input (temporary h xs))
    (c.caller (temporary h xs)) xs m = some (normal 5 (done h c xs) xs)
  created : Canonical.Created 5 (done h c xs) xs
  descriptors : ResolvedRequest.Shape (done h c xs) xs

theorem answer (h : Memory) {f : Normalize} {m : Match} {c : Choice} {xs : Tags}
    (literal : Request xs) (facts : Data f m c xs) : Answer h f m c xs := by
  have got : (c.caller (temporary h xs)).node h.nodes.length = some (output 5 xs) := by
    have node := Heap.node_allocate h (output 5 xs)
    cases c with
    | absent => exact node
    | lookup | fit => exact Heap.allocate_preserves node _
  have read : collect f [] xs = some xs := canonicalized facts.stable (seen:=[]) literal.distinct
  have applied := Filter.applied (temporary h xs) c m literal.small
  have out := applied.result
  have created := applied.created
  rw [(positive_iff m c xs).mpr facts.positive] at out created
  refine ⟨?_,got,fun call ops => traversed (raw:=xs) call ops
    got literal.small read literal.valid,read,?_,?_,applied,out,created,
    ResolvedRequest.shape created⟩
  · rw [Arrays.literal,List.length_map,List.length_map,ite_eq_left literal.small,output,
      ArrayCallback.Dense.buffer,List.length_map]
  · intro known call ops
    exact Canonical.dense (raw:=xs) (proto:=some 5) call ops got literal.small known
  · intro t eq known call ops
    cases eq
    exact Canonical.one call ops known

end JsProof.Objects.Intl.SupportedAll

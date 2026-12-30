import ObjectIntlAvailability

/-!
The dense request is read before options. The tag matcher hypotheses
alone determine the singleton returned to all clients, in either mode,
even if a service uses a completely different default language.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Availability
open Values (Text)
open ResolvedRequest (Resolution collect Traversed traversed)
open Canonical (Tags output normal)
open Locales (text)
open Filter (Match Choice Memory)

def backing (h : Memory) (tag : Text) (pair : Bool) :=
  (h.allocate (output 5 (request tag pair))).2

def ready (d : Resolution) (h : Memory) (c : Choice) (pair : Bool) :=
  c.ready (backing h d.tag pair)

structure Response (d : Resolution) (h : Memory) (c : Choice) (pair : Bool)
    (m : Match) : Prop where
  literal : Arrays.literal (some 5) (((request d.tag pair).map text).map some) =
    some (output 5 (request d.tag pair))
  array : (c.caller (backing h d.tag pair)).node h.nodes.length =
    some (output 5 (request d.tag pair))
  read : ∀ call ops, Traversed d.normalize call ops (c.caller (backing h d.tag pair))
    h.nodes.length (request d.tag pair) (request d.tag pair)
  concrete : Stable Canonical.canonical d.tag pair → ∀ call ops,
    Canonical.collectInput (Canonical.plain call ops 5 2)
      (c.caller (backing h d.tag pair)) (.object h.nodes.length) =
      some (.normal (request d.tag pair),c.caller (backing h d.tag pair))
  matcher : Filter.Applied (backing h d.tag pair) c (request d.tag pair) m
  returned : Filter.applyFilter .plain (c.input (backing h d.tag pair))
    (c.caller (backing h d.tag pair)) (request d.tag pair) m =
    some (normal 5 (ready d h c pair) [d.tag])
  singleton : Canonical.Created 5 (ready d h c pair) [d.tag]

theorem response {d : Resolution} {c : Choice} {pair : Bool} {m : Match}
    (dta : Data d m c pair) (h : Memory) : Response d h c pair m := by
  have bound : (request d.tag pair).length ≤ Arrays.maxLength := by
    cases pair
    · exact (by decide : 1 ≤ Arrays.maxLength)
    · exact (by decide : 2 ≤ Arrays.maxLength)
  have got : (c.caller (backing h d.tag pair)).node h.nodes.length =
      some (output 5 (request d.tag pair)) := by
    have node := Heap.node_allocate h (output 5 (request d.tag pair))
    cases c with
    | absent => exact node
    | lookup | fit => exact Heap.allocate_preserves node _
  have read := canonicalized dta.separate dta.normalized
  have a := Filter.applied (backing h d.tag pair) c m bound
  have out := a.result
  have created := a.created
  rw [(iff_singletons dta.separate m c).mpr dta.answers] at out created
  refine ⟨?_,got,fun call ops => traversed (raw:=request d.tag pair) call ops
    got bound read (inputs d pair),?_,a,out,created⟩
  · rw [Arrays.literal,List.length_map,List.length_map,ite_eq_left bound,output,
      ArrayCallback.Dense.buffer,List.length_map]
  · intro stable call ops
    have known := canonicalized dta.separate stable
    rw [ResolvedRequest.specialize] at known
    exact Canonical.dense (raw:=request d.tag pair) (proto:=some 5) call ops got bound known

end JsProof.Objects.Intl.Availability

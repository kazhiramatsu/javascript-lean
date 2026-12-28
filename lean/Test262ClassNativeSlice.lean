import Test262ClassNativeConstruct
import ObjectSpeciesConstructor

/-!
ArrayBuffer.prototype.slice with fixed, attached, privately allocated
buffers. The inherited @@species getter returns its actual receiver.
The fresh result must be a distinct buffer with sufficient capacity.
No contents are observable in this grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Installed Memory)
open Heritage (World Builtin Arg Body Fault Input Birth)
open TypedArrays (Element Fixed)

def species : SymbolId := Symbols.Constant.species.id

def withSpecies (name : String) : Option (World × ObjectId) := do
  let w ← prepare "ArrayBuffer" name (.buffer false)
  let root ← w.heap.node w.root.ctor
  let (id,h) := w.heap.allocate {}
  let root := root.put (.symbol species) (.accessor (some id) none false true)
  return ({w with heap := h.setNode w.root.ctor root},id)

def hooks (ctor getter : ObjectId) : Calls Memory := fun fn self args h =>
  if fn = getter ∧ self = .object ctor ∧ args = [] then (.normal self,h) else (.typeError,h)

def selection (w : World) (ctor getter : ObjectId) : SpeciesConstructor.Ops Memory where
  intrinsic := w.root.ctor
  species := species
  getter := hooks ctor getter
  fuel := w.heap.nodes.length
  constructible _ id := decide (id = ctor ∨ id = w.root.ctor)

def amount (p : Cuts) (n : Nat) := min p.last n - min p.first n

theorem fits (p : Cuts) (n : Nat) : min p.first n + amount p n ≤ n := by
  rw [amount]
  by_cases le : min p.first n ≤ min p.last n
  · rw [Nat.add_sub_of_le le]
    exact Nat.min_le_right _ _
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge le),Nat.add_zero]
    exact Nat.min_le_right _ _

def membership (w : World) (i c : ObjectId) : Option Unit := do
  let ok ← Heritage.hasInstance w.heap i c
  guard ok

def slice (p : Cuts) : Option Unit := do
  let (w,getter) ← withSpecies p.name
  let (id,.buffer false size,u) ← create w p.name (.natural p.count) | none
  let (cls,_) ← Heritage.bodyFor u p.name
  let (.normal chosen,h) ← SpeciesConstructor.run (selection u cls.ctor getter) u.heap id | none
  guard (decide (chosen = cls.ctor))
  let n := amount p size
  let (result,.buffer false final,t) ← create {u with heap := h} p.name (.natural n) | none
  guard (decide (id ≠ result ∧ n ≤ final))
  membership t result cls.ctor
  membership t result t.root.ctor

def Member (w : World) (i c : ObjectId) :=
  ∃ proto, Heritage.fromConstructor w.heap c = some proto ∧ Objects.Reach w.heap i proto

def Sliced (p : Cuts) := ∃ w getter id size u cls body h result final t,
  withSpecies p.name = some (w,getter) ∧
  Built w p.name (.natural p.count) id (.buffer false size) u ∧
  Heritage.bodyFor u p.name = some (cls,body) ∧
  SpeciesConstructor.Selected (selection u cls.ctor getter) u.heap id (.normal cls.ctor,h) ∧
  Built {u with heap := h} p.name (.natural (amount p size)) result (.buffer false final) t ∧
  id ≠ result ∧ amount p size ≤ final ∧ min p.first size + amount p size ≤ size ∧
  Member t result cls.ctor ∧ Member t result t.root.ctor

theorem member {w i c} (ok : membership w i c = some ()) : Member w i c := by
  obtain ⟨_,found,asserted⟩ := unpack ok
  obtain ⟨_,lookup,path⟩ := Heritage.membership found
  exact ⟨_,lookup,path.mp (guarded asserted)⟩

theorem sliced {p : Cuts} (ok : slice p = some ()) : Sliced p := by
  obtain ⟨⟨_,_⟩,prep,more⟩ := unpack ok
  obtain ⟨⟨_,kind,_⟩,made,more⟩ := unpack more
  cases kind <;> try cases more
  rename_i shared _
  cases shared <;> try cases more
  obtain ⟨⟨_,_⟩,found,more⟩ := unpack more
  obtain ⟨⟨res,_⟩,species,more⟩ := unpack more
  cases res <;> try cases more
  obtain ⟨_,chosen,more⟩ := unpack more
  have eq := of_decide_eq_true (guarded chosen)
  rw [eq] at species
  obtain ⟨⟨_,kind,_⟩,built,more⟩ := unpack more
  cases kind <;> try cases more
  rename_i shared _
  cases shared <;> try cases more
  obtain ⟨_,fresh,more⟩ := unpack more
  obtain ⟨⟨⟩,cls,root⟩ := unpack more
  have checks := of_decide_eq_true (guarded fresh)
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,prep,created made,found,SpeciesConstructor.run_iff.mp species,
    created built,checks.1,checks.2,fits _ _,member cls,member root⟩
end JsProof.Test262.ClassNative

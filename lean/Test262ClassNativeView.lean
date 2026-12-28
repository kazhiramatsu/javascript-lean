import Test262ClassNativeAbsent
import ObjectDataViewAllocation

/-!
Tie the view birth and the observable buffer getter to the shared
DataView constructor checked before and after allocation. The input is
fixed, offset zero, implicit length, no detachment or getter effects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Installed Memory)
open Heritage (World Builtin Arg Body Fault Input Birth)
open TypedArrays (Element Fixed)

namespace View
open DataViews.Construction

def input (b : Option ObjectId) (n : Nat) : DataViews.Construction.Input Unit where
  newTarget := true
  buffer := b
  fixed := true
  offset s := (.ok 0,s)
  count := none
  observe _ _ := .live n

def assign (i proto : ObjectId) : Allocate Unit := fun s => (.ok ⟨i,proto⟩,s)
def slot (b n : Nat) : DataViews.Slot := ⟨b,0,some n⟩
def slots (i b n : Nat) : DataViews.Slots := fun j => if j = i then some (slot b n) else none

theorem initialized (b n i proto : Nat) :
    Constructs (input (some b) n) (assign i proto) ()
      (.ok ⟨⟨i,proto⟩,slot b n⟩,()) := by
  apply constructs_iff.mp
  simp only [run,beginView,input,assign,extent,implicitLength,install,Candidate.endByte,
    slot,ite_true,Nat.zero_le]
  <;> rfl

theorem invalid (make : Allocate Unit) :
    Constructs (input none 0) make () (.error .brand,()) :=
  constructs_iff.mp rfl

theorem buffer (b n i : Nat) (observe : TypedArrays.Observe) :
    DataViews.get (slots i b n) observe (.object i) .buffer = .ok (.object b) := by
  rw [DataViews.get,DataViews.read,slots,ite_eq_left rfl]
  rfl

end View

def view (p : Views) : Option Unit := do
  let w ← prepare "DataView" p.name .view
  let t ← w.buffer p.buffer p.count
  let (b,n) ← Classes.lookup p.buffer t.buffers
  let (i,.view slot actual,u) ← create t p.name (.buffer p.buffer) | none
  let some obj := u.heap.node i | none
  let some proto := obj.prototype | none
  let (.ok built,_) := DataViews.Construction.run (View.input (some b) n)
    (View.assign i proto) () | none
  guard (decide (built.slot.buffer = slot ∧ slot = b ∧ n = p.count ∧ actual = p.count))
  let .ok (.object seen) := DataViews.get (View.slots i slot n) (fun _ => .live n)
    (.object i) .buffer | none
  guard (decide (seen = b))
  let _ ← absent u p.name
  return ()

def Viewed (p : Views) := ∃ w t b i u obj proto z,
  prepare "DataView" p.name .view = some w ∧ w.buffer p.buffer p.count = some t ∧
  Classes.lookup p.buffer t.buffers = some (b,p.count) ∧
  Built t p.name (.buffer p.buffer) i (.view b p.count) u ∧ u.heap.node i = some obj ∧
  obj.prototype = some proto ∧
  DataViews.Construction.Constructs (View.input (some b) p.count) (View.assign i proto) ()
    (.ok ⟨⟨i,proto⟩,View.slot b p.count⟩,()) ∧
  (∀ observe, DataViews.get (View.slots i b p.count) observe (.object i) .buffer = .ok (.object b)) ∧
  Absent u p.name z ∧
  (∀ make, DataViews.Construction.Constructs (View.input none 0) make () (.error .brand,()))

theorem viewed {p : Views} (ok : view p = some ()) : Viewed p := by
  obtain ⟨_,prep,more⟩ := unpack ok
  obtain ⟨_,base,more⟩ := unpack more
  obtain ⟨⟨b,n⟩,found,more⟩ := unpack more
  obtain ⟨⟨i,kind,u⟩,made,more⟩ := unpack more
  cases kind <;> try cases more
  rename_i slot actual
  dsimp only at more
  cases own : u.heap.node i with
  | none => rw [own] at more;cases more
  | some obj =>
    rw [own] at more
    dsimp only at more
    cases edge : obj.prototype with
    | none => rw [edge] at more;cases more
    | some proto =>
      rw [edge] at more
      dsimp only at more
      rw [DataViews.Construction.constructs_iff.mpr (View.initialized _ _ _ _)] at more
      obtain ⟨_,same,more⟩ := unpack more
      obtain ⟨_,rfl,rfl,rfl⟩ := of_decide_eq_true (guarded same)
      rw [View.buffer] at more
      obtain ⟨_,_,more⟩ := unpack more
      obtain ⟨_,_,more⟩ := unpack more
      obtain ⟨_,next,_⟩ := unpack more
      exact ⟨_,_,_,_,_,_,_,_,prep,base,found,created made,own,edge,
        View.initialized _ _ _ _,View.buffer _ _ _,rejected next,View.invalid⟩
end JsProof.Test262.ClassNative

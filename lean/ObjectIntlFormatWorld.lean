import ObjectIntlFormatRealm

/-!
Allocate a distinct NumberFormat instance with per-instance settings
and then read the format accessor with the original receiver.
The getter operates on the existing Bound.State slot tables.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Format
open Values (Text)
open Options (field)

structure World where
  heap : Bound.State
  settings : ObjectId → Option Settings

def indexed (w : World) := w.heap.nodes.length
def emptyWorld (r : Request) : World := ⟨initial r,fun _ => none⟩
def created (w : World) := (Bound.create .number 3 w.heap).2

def build (d : Data) (r : Request) (w : World) : World :=
  ⟨stage r (created w),Bound.update w.settings (indexed w) (slots d r)⟩

def remember (i : Nat) (w : World) : World :=
  ⟨(Bound.remember .number 4 i w.heap).2,w.settings⟩

def method (legacy : Bool) (fallback : Bound.Fallback) : Calls Bound.Data :=
  fun fn this _ h => if fn = 9 then Bound.getter .number 4 legacy fallback this h
    else (.typeError,h)

def Access (i f : Nat) (w t : World) := ∀ legacy fallback,
  Get (method legacy fallback) w.heap i formatKey (.object i) 2 (.normal (.object f),t.heap)

variable {d : Data} {r : Request} {w t : World} {i f : Nat}

theorem accessor (a : Frame r w.heap) (node : w.heap.node i = some {prototype:=some 3})
    (run : ∀ legacy fallback, Bound.getter .number 4 legacy fallback (.object i) w.heap =
      (.normal (.object f),t.heap)) : Access i f w t := by
  intro legacy fallback
  refine ⟨some ⟨3,formatSlot⟩,.parent node rfl rfl
    (.own a.format (Object.own_put _ _ _)),?_⟩
  rw [← run legacy fallback]
  exact Read.getter (g:=9)

theorem staged_node {h : Bound.State} {o : Object} (hit : h.node i = some o) (r : Request) :
    (stage r h).node i = some o := by
  unfold stage;split
  · exact Heap.allocate_preserves hit _
  · exact hit

theorem staged_data (h : Bound.State) (r : Request) : (stage r h).extra = h.extra := by
  unfold stage;split <;> rfl

theorem staged_le (h : Bound.State) (r : Request) :
    h.nodes.length ≤ (stage r h).nodes.length := by
  unfold stage;split
  · change _ ≤ (h.nodes ++ [({} : Object)]).length
    rw [List.length_append];exact Nat.le_add_right _ _
  · exact Nat.le_refl _

theorem build_growth (d : Data) (r : Request) (w : World) : indexed w < indexed (build d r w) := by
  apply Nat.lt_of_lt_of_le _ (staged_le (created w) r)
  change w.heap.nodes.length < (w.heap.nodes ++ [({prototype:=some 3} : Object)]).length
  rw [List.length_append];exact Nat.lt_succ_self _

theorem remember_growth (i : Nat) (w : World) : indexed w < indexed (remember i w) := by
  change w.heap.nodes.length < (w.heap.nodes ++ [({prototype:=some 4} : Object)]).length
  rw [List.length_append];exact Nat.lt_succ_self _

structure Built (d : Data) (r : Request) (w : World) : Prop where
  fresh : w.heap.node (indexed w) = none
  locales : Reads r (created w)
  options : ∀ call, Digits.Access.Walk call (build d r w).heap
    (address r (created w)) (ordinary r) (Options.names .number)
  digits : Digits.Access.Read (ordinary r) r.options.digits
  checked : Checked d.width r.options
  ready : Frame r (build d r w).heap
  node : (build d r w).heap.node (indexed w) = some {prototype:=some 3}
  slotsRead : (build d r w).settings (indexed w) = some (slots d r)
  init : (build d r w).heap.extra.instances (indexed w) = some ⟨.number,none⟩

theorem built (d : Data) (ready : Frame r w.heap) : Built d r w := by
  obtain ⟨fresh,node,hit⟩ := Bound.created .number 3 w.heap
  refine ⟨fresh,ready.created.locales,ready.created.options,Frame.bagRead _,
    checked _ _,ready.created.staged,staged_node node _,Bound.self ..,?_⟩
  change (stage r (created w)).extra.instances (indexed w) = _
  rw [staged_data];exact hit

end JsProof.Objects.Intl.Format

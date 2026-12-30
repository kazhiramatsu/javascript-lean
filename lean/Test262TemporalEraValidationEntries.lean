import Test262TemporalEraValidationSession

/-!
A mixed-case row retains its own pair of data properties through
all later allocations. Lists of calendar names hold strings directly
without allocating any wrapper object.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEraValidation
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil EraValidation
open TemporalTypes (TypeErrorInfo Fault)
open TemporalInvalid (Realm Site)
open GeneratorMeta (ascii key str)
open TemporalLunarDelta (numeric present allRead)
open Objects.Intl hiding Request
open TemporalTypes (Global Caught)
open TemporalMonthBound (LiteralObject literal)
open TemporalMonthCap (Allocated Dense allocate)
open TemporalLunarDelta (Preserves)

variable {g : Scenario} {a : Row} {p : Program} {f : Fault}
variable {q : Request} {v : Payload} {yes : Bool}
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i j n : Nat}
variable {rs : List Row} {h h' : Heap S} {vs : List Objects.Value} {value : Objects.Value}

def Visible (r : Realm) (h : Heap S) (g : Scenario) (a : Row) (value : Objects.Value) :=
  if g.style = .mixed then ∃ i, value = .object i ∧
    h.node i = some (TemporalMonthBound.bag r (rowFields a)) ∧ TagOrder.ordinary (rowFields a)
  else value = str a.system.name

theorem Visible.keep (vis : Visible r h g a value) (keep : Preserves h h') : Visible r h' g a value := by
  unfold Visible at *
  split <;> rename_i style
  · rw [ite_eq_left style] at vis
    obtain ⟨i,x,node,keys⟩ := vis
    exact ⟨i,x,keep _ _ node,keys⟩
  · rw [ite_eq_right style] at vis
    exact vis

def Loaded (h : Heap S) (g : Scenario) (a : Row) (value : Objects.Value) :=
  if g.style = .mixed then ∃ i, value = .object i ∧ allRead h i (rowFields a)
  else value = str a.system.name

theorem loaded (vis : Visible r h g a value) : Loaded h g a value := by
  unfold Loaded
  unfold Visible at vis
  split <;> rename_i style
  · rw [ite_eq_left style] at vis
    obtain ⟨i,x,node,keys⟩ := vis
    exact ⟨i,x,TemporalLunarDelta.readAll (r:=TemporalMonthReference.host r) node keys⟩
  · rw [ite_eq_right style] at vis
    exact vis

def Built (r : Realm) (g : Scenario) (a : Row) (w : World S) (value : Objects.Value) (t : World S) :=
  if g.style = .mixed then
    value = .object w.heap.nodes.length ∧ LiteralObject r w (rowFields a) t
  else value = str a.system.name ∧ t = w

theorem entry (r : Realm) (w : World S) (ok : checkRow g true a) :
    ∃ value t, Built r g a w value t ∧ Visible r t.heap g a value ∧ w.extendsHeap t := by
  unfold Built Visible
  by_cases style : g.style = .mixed
  · have keys := ((failed ok).next style).1.fields
    obtain ⟨t,bag,ex⟩ := literal r w keys
    refine ⟨.object w.heap.nodes.length,t,?_,?_,ex⟩
    · rw [ite_eq_left style]; exact ⟨rfl,bag⟩
    · rw [ite_eq_left style]; exact ⟨_,rfl,bag.2.2.1,keys⟩
  · exact ⟨str a.system.name,w,by rw [ite_eq_right style];exact ⟨rfl,rfl⟩,
      by rw [ite_eq_right style],World.unchanged w⟩

end JsProof.Test262.TemporalEraValidation

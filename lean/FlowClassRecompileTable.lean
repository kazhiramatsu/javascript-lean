import FlowClassRecompileEffect

/-! Slot tables are functions. All observers use the pointwise relation,
    so agreement does not require a function equality axiom. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.Recompile
open Objects
open Objects.RegExpRecompile
open Values (Text)
open OrdinaryAccess (Dispatcher Dispatches)
open Linear (machine effect sequence fetch Cell)
variable {α S : Type}
variable {port : Port α S} {r : Runtime α S}
variable {m n : Memory α S}

structure Same (m n : Memory α S) : Prop where
  heap : m.heap = n.heap
  slot : ∀ i, m.slots i = n.slots i

theorem Same.refl (m : Memory α S) : Same m m := ⟨rfl,fun _ => rfl⟩

theorem Same.edit (eq : Same m n) (h : Heap S) :
    Same {m with heap := h} {n with heap := h} :=
  ⟨rfl,eq.slot⟩

theorem Same.install (eq : Same m n) (i p h) : Same (m.install i p h) (n.install i p h) := by
  refine ⟨rfl,fun k => ?_⟩
  by_cases current : k = i
  · subst k; rw [here,here]
  rw [other _ _ _ current,other _ _ _ current,eq.slot]

theorem Same.pattern (eq : Same m n) (x) : m.read x = n.read x := by
  cases x with
  | object i => exact eq.slot i
  | _ => rfl

theorem Same.brand (eq : Same m n) (x) : require m x = require n x := by
  cases x with
  | object i => rw [require,require,eq.slot]
  | _ => rfl

def Respects (r : Runtime α S) := ∀ {m n x a t}, Same m n →
  r.coerce m x = some (a,t) → ∃ u, r.coerce n x = some (a,u) ∧ Same t u

theorem Same.input (eq : Same m n) (keep : Respects r) {x a t}
    (first : input r m x = some (a,t)) :
    ∃ u, input r n x = some (a,u) ∧ Same t u := by
  rcases x with (_|_|_|_|_|_)|_|_ <;>
    first | (cases first;exact ⟨n,rfl,eq⟩) | exact keep eq first

end JsProof.Flow.Recompile

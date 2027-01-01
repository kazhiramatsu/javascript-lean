import FlowArrayBrandMatch
import FlowErrorCause

/-!
Object.prototype.toString on an object. A revoked proxy terminates
before any property access. The override can change the heap without
changing the already sampled default tag. The length hypothesis
concerns only a completed string, never a failed getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ObjectMethods
open Objects
open Objects.Tagging (builtin render)
open Proxy (Agrees lift)
variable {sys : Machine} {m : Module} {s t : World} {i : Nat} {r : Reply}
  {op : Tagging.Operations Slots} {tag : Values.Text} {p : Action Val}
  {q : Option (Outcome Slots Val)}

def fits (value : Val) := ∃ units, value = text units ∧ units.length ≤ 9007199254740991

def Ready (sys : Machine) (m : Module) (op : Tagging.Operations Slots)
    (s : World) (i : Nat) : Prop :=
  op.brands = Proxy.brands ∧ Proxy.brands.Ordered s.heap ∧
  (∃ o, s.heap.node i = some o) ∧
  ∀ array, Arrays.Classifies Proxy.brands s.heap (.object i) (.normal array) →
    op.slots s.heap i = slots m s.heap i ∧
    Agrees sys (Act.readAt m i tagKey) s (op.get s.heap i tagKey (.object i)) ∧
    ∀ v h, op.get s.heap i tagKey (.object i) = some (.normal v,h) →
      fits (render (builtin array (slots m s.heap i)) v)

theorem after_get (read : Agrees sys p s q)
    (size : ∀ v h, q = some (.normal v,h) → fits (render tag v)) :
    Agrees sys (Act.bind p fun v =>
      let result := render tag v
      if let .primitive (.text units) := result then
        if units.length ≤ 9007199254740991 then Act.pure result
        else .blocked "object string length"
      else .blocked "invalid object tag") s (q.map (Outcome.map (render tag))) := by
  cases q with
  | none =>
    intro r u ran
    obtain ⟨_,_,first,_⟩ := Runs.bind_iff.mp ran
    exact read _ _ first
  | some pair =>
    obtain ⟨c,h⟩ := pair
    change Runs sys p s (lift c) {s with heap := h} at read
    rw [Option.map_some]
    cases c with
    | typeError | throwValue => exact read.aborted
    | normal v =>
      obtain ⟨units,measured,ok⟩ := size v h rfl
      change Runs sys (_ : Action Val) s (.ok (render tag v)) {s with heap := h}
      apply read.thenDo
      dsimp only
      rw [measured,text]
      dsimp only
      rw [ite_eq_left ok]
      exact .done

theorem coerce_object (op : Tagging.Operations Slots) (h : Heap) (i : Nat) :
    Lineage.coerce op.realm h (.object i) = some (.normal i,h) := rfl

theorem display_agrees (ready : Ready sys m op s i) :
    Agrees sys (display m i) s (Tagging.run op s.heap (.object i)) := by
  obtain ⟨same,valid,⟨o,node⟩,get⟩ := ready
  obtain ⟨c,observed,hit,possible⟩ := Proxy.array_match valid node
  rw [display,Tagging.coerced (coerce_object op s.heap i),Tagging.finish,same,observed]
  apply Agrees.read
  have step : Runs sys (Proxy.array s.heap i) s (lift c) s := Runs.lift hit
  cases c with
  | throwValue e => exact False.elim (possible e rfl)
  | typeError => exact step.aborted
  | normal array =>
    obtain ⟨sampled,read,size⟩ := get array (Arrays.classify_sound observed)
    dsimp only
    rw [sampled]
    exact Errors.next (h := s.heap) step (after_get read size)

theorem display_iff (ready : Ready sys m op s i) :
    Runs sys (stringify m (.object i)) s r t ↔
      ∃ c h, Tagging.Describes op s.heap (.object i) (c,h) ∧ r = lift c ∧ t = {s with heap := h} := by
  have valid : Tagging.Ordered op s.heap (.object i) := by
    intro j h eq
    rw [coerce_object] at eq
    cases eq
    rw [ready.1]
    exact ready.2.1
  rw [stringify,(display_agrees ready).iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr (Tagging.run_iff valid) Iff.rfl

end JsProof.Flow.ObjectMethods

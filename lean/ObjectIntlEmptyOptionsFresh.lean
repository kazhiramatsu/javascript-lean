import ObjectIntlOptionGate
import ObjectIntlSnapshotFresh

/-!
An undefined options argument gives a fresh null-prototype receiver.
Even throwing getters installed on the realm prototype are unreachable.
The theorem covers arbitrary option schedules and arbitrary caller heaps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.EmptyOptions
open Options
variable {S A : Type}

def fresh (h : Heap S) := (h.allocate {}).2

theorem missed (call : Calls S) (h : Heap S) (k : Key) :
    Get call (fresh h) h.nodes.length k (.object h.nodes.length) 2 (.normal .undef,fresh h) :=
  ⟨none,.missing (o:={}) (h.node_allocate {}) rfl rfl,.absent⟩

theorem absent {s : Service} (other : s ≠ .display) (k : Key) :
    expected s k = .undef := ite_eq_right (fun p => other p.1)

theorem isolated {s : Service} (other : s ≠ .display) (h : Heap S) (call : Calls S)
    (ks : List Key) (after : Heap S → Option (Outcome S A)) :
    inspect s call h.nodes.length after ks (fresh h) = after (fresh h) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [inspect,get_iff.mp (missed call h k),absent other]
    exact ih

structure Clean (s : Service) (h : Heap S) : Prop where
  prepares : ∀ ops : Assign.Ops S, (Site.mk s false).prepare ops h .undef =
    some ⟨.normal h.nodes.length,fresh h,[]⟩
  nullPrototype : (fresh h).node h.nodes.length = some {}
  preserves : ∀ i o, h.node i = some o → (fresh h).node i = some o
  misses : ∀ call k, Get call (fresh h) h.nodes.length k (.object h.nodes.length)
    2 (.normal .undef,fresh h)
  inspects : ∀ call, inspect s call h.nodes.length (fun u => some (.normal (),u))
    (keys s) (fresh h) = some (.normal (),fresh h)

theorem clean {s} (other : s ≠ .display) (h : Heap S) : Clean s h := by
  have ok : (Site.mk s false).required = false := by
    unfold Site.required
    rw [decide_eq_false other]
    rfl
  exact ⟨fun ops => Site.empty ok ops h,h.node_allocate {},fun _ _ hold =>
    Heap.allocate_preserves hold {},fun call => missed call h,
    fun call => isolated other h call _ _⟩

/-- Lift the default decoder to actual Get operations in the caller's heap.
There are no conversions while the option is absent. -/
inductive Loaded (s : Service) (call : Calls S) (h : Heap S) :
    List String → Record.Results → Prop where
  | done : Loaded s call h [] []
  | step : Get call (fresh h) h.nodes.length (field k) (.object h.nodes.length)
      2 (.normal .undef,fresh h) →
      Record.Applied [] s k .undef t → Loaded s call h rest ts →
      Loaded s call h (k :: rest) ((k,t) :: ts)

theorem loaded (call : Calls S) (h : Heap S) {s ks ts}
    (ok : Record.run s [] ks = some ts) : Loaded s call h ks ts := by
  induction ks generalizing ts with
  | nil => cases ok; exact .done
  | cons k ks ih =>
    rw [Record.run] at ok
    obtain ⟨t,got,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨ts,rest,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact .step (missed _ _ _) (Record.decoded [] got) (ih rest)

end JsProof.Objects.Intl.EmptyOptions

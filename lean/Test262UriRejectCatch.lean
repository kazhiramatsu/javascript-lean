import Test262UriRejectBrand
import Test262NumericUnits

/-!
Caught exceptions are fresh URIError instances. Successful catches use a new heap in the next iteration while preserving the constructor. Growth counts abstract allocations without assuming a concrete garbage collector.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriReject
open JsProof.Values
open UriCodec (Mode escape Malformed)

open ErrorFamily (World Message)
open JsProof.Objects

def Converts (s : Text) :=
  Strings.Coerced NumericPrefix.flat NumericPrefix.empty (.primitive (.text s))
    .string NumericPrefix.flat.codec.asText (.normal s,NumericPrefix.empty)

theorem convert (valid : Text.Representable s) : Converts s := by
  have render : NumericPrefix.flat.codec.asText (.primitive (.text s)) =
      some (.normal s) := by
    change (if Strings.allowed s then some (Objects.Completion.normal s) else none) = _
    exact ite_eq_left (Strings.allowed_iff.mpr valid)
  exact Strings.Coerced.value (Objects.Conversion.Exotic.run_iff.mp rfl) render

def Reject (m : Mode) (s : Text) :=
  Converts s ∧ UriCodec.Decodes m s .uriError

/-- No user code participates in coercing the already primitive string.
The message may differ at each internal error allocation. -/
def Caught (m : Mode) (s : Text) (h t : World) :=
  Reject m s ∧ ∃ msg value, h.build native.proto msg = (value,t) ∧ instanceOf t value

theorem catchable (ok : Reject m s) (ready : Ready h) (msg : Message) :
    Ready (h.build native.proto msg).2 ∧ Caught m s h (h.build native.proto msg).2 := by
  obtain ⟨stable,brand,_⟩ := trap ready msg
  exact ⟨stable,ok,msg,_,rfl,brand⟩

theorem Caught.growth (ok : Caught m s h t) : t.heap.nodes.length = h.heap.nodes.length + 1 := by
  obtain ⟨_,msg,_,eq,_⟩ := ok
  cases eq
  change (h.heap.nodes ++ [_]).length = _
  rw [List.length_append]
  rfl

theorem Caught.continues (ok : Caught m s h t) (ready : Ready h) : Ready t := by
  obtain ⟨_,msg,_,eq,_⟩ := ok
  cases eq
  exact ready.build msg

inductive Repeated (step : Nat → World → World → Prop) : Nat → Nat → World → World → Prop where
  | done : Repeated step i 0 h h
  | next : step i h t → Repeated step (i+1) n t v → Repeated step i (n+1) h v

theorem repeat_all {step : Nat → World → World → Prop} (n i : Nat)
    (runs : ∀ j, i ≤ j → j < i+n → ∀ h, Ready h → ∃ t, Ready t ∧ step j h t)
    (ready : Ready h) : ∃ t, Ready t ∧ Repeated step i n h t := by
  induction n generalizing i h with
  | zero => exact ⟨h,ready,.done⟩
  | succ n ih =>
    have eq : i+n.succ = (i+1)+n := by rw [Nat.succ_add,Nat.add_succ]
    rw [eq] at runs
    obtain ⟨t,stable,first⟩ := runs _ (Nat.le_refl _) (Nat.le_add_right _ _) h ready
    obtain ⟨u,last,rest⟩ := ih (i+1) (fun j le => runs _ (Nat.le_trans (Nat.le_succ i) le)) stable
    exact ⟨_,last,.next first rest⟩

theorem Repeated.growth (run : Repeated step i n h t)
    (one : ∀ j v w, step j v w → w.heap.nodes.length = v.heap.nodes.length + k) :
    t.heap.nodes.length = h.heap.nodes.length + n*k := by
  induction run with
  | done => rw [Nat.zero_mul,Nat.add_zero]
  | next hit _ ih =>
    rw [ih,one _ _ _ hit,Nat.succ_mul,Nat.add_assoc,Nat.add_comm k]

theorem repeated_catches {s : Nat → Text} (n i : Nat)
    (all : ∀ j, i ≤ j → j < i+n → Reject m (s j)) (ready : Ready h) :
    ∃ t, Ready t ∧ Repeated (fun j => Caught m (s j)) i n h t := by
  apply repeat_all n i _ ready
  intro j lo hi t state
  exact ⟨_,catchable (all _ lo hi) state .absent⟩

theorem caught_count {s : Nat → Text}
    (run : Repeated (fun j => Caught m (s j)) i n h t) :
    t.heap.nodes.length = h.heap.nodes.length + n := by
  have eq := run.growth (k:=1) (fun _ _ _ hit => Caught.growth hit)
  rw [Nat.mul_one] at eq
  exact eq

end JsProof.Test262.UriReject

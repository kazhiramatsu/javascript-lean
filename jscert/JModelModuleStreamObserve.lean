import JModelModuleStreamProduce

/-!
The second consumer is inspected only after successful checks for the
first. The helper observes empty callback arguments. In particular, a
failed assertion cannot be counted as a successful notification.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.StreamObserve
open Test262 Test262.DynamicStreams
open StreamProduce (ArrayRun ProducerState array_iff producer_iff)
open StreamWatch (Checked checked_iff)
open ModuleDynamic (returned assertionFailed)
variable {p : DynamicStreams.Program} {a b : Schedule}

def Accepted (p : DynamicStreams.Program) (a b : Schedule) :=
  match p.other with
  | none => Checked p.values .loop a p.values
  | some expected => Checked p.values .direct a p.values ∧
      Checked p.values .explicit b expected

theorem success (v : Option Bool) :
    (v >>= fun ok => finish true (if ok then returned else assertionFailed)) =
      some ⟨.scalar .undef,[[]]⟩ ↔ v = some true := by
  match v with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some false => exact ⟨fun h => (by cases h),fun h => nomatch h⟩
  | some true => exact ⟨fun _ => rfl,fun _ => helper_notice⟩

theorem sequential (v w : Option Bool) :
    (v >>= fun ok => if ok then
        (w >>= fun pass => finish true (if pass then returned else assertionFailed))
      else finish true assertionFailed) = some ⟨.scalar .undef,[[]]⟩ ↔
      v = some true ∧ w = some true := by
  match v with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some false => exact ⟨fun h => (by cases h),fun h => nomatch h.1⟩
  | some true => exact ⟨fun h => ⟨rfl,(success w).mp h⟩,fun h => (success w).mpr h.2⟩

theorem accepted_iff : Accepted p a b ↔ client p a b = some ⟨.scalar .undef,[[]]⟩ := by
  rw [Accepted,client]
  cases p.other with
  | none => exact checked_iff.trans (success _).symm
  | some expected =>
    exact (and_congr checked_iff checked_iff).trans (sequential _ _).symm

theorem clean_iff : (∀ a b, Accepted p a b) ↔ Clean p :=
  ⟨fun h a b => accepted_iff.mp (h a b),fun h a b => accepted_iff.mpr (h a b)⟩

def Profile (p : DynamicStreams.Program) : Form → Prop
  | .loop => ArrayRun p
  | .generator => ProducerState p .loop p.values ∧ ∀ a b, Accepted p a b
  | .paired => ProducerState p .direct p.values ∧ ProducerState p .explicit p.values ∧
      p.other = some p.values ∧ ∀ a b, Accepted p a b

theorem profile_iff : Profile p f ↔ Observed p f := by
  cases f with
  | loop =>
    constructor
    · intro h; exact .loop (array_iff.mp h)
    · intro h; cases h with | loop ran => exact array_iff.mpr ran
  | generator =>
    constructor
    · rintro ⟨prod,clients⟩; exact .generator (producer_iff.mp prod) (clean_iff.mp clients)
    · intro h; cases h with
      | generator ran ok => exact ⟨producer_iff.mpr ran,clean_iff.mpr ok⟩
  | paired =>
    constructor
    · rintro ⟨l,r,checks,clients⟩
      exact .paired (producer_iff.mp l) (producer_iff.mp r) checks (clean_iff.mp clients)
    · intro h; cases h with
      | paired l r eq ok => exact ⟨producer_iff.mpr l,producer_iff.mpr r,eq,clean_iff.mpr ok⟩

theorem bad_second {expected : Results} (h : p.other = some expected) (wrong : p.values ≠ expected)
    (a b : Schedule) : client p a b ≠ some ⟨.scalar .undef,[[]]⟩ := by
  intro done
  have ok := accepted_iff.mpr done
  rw [Accepted,h] at ok
  exact StreamWatch.mismatch b .explicit wrong ok.2

end JsProof.JSCert.Registered.StreamObserve

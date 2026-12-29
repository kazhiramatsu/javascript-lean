import ObjectTemporalCoerceOptionGate

/-!
The Symbol case is abrupt in ToString. The other invalid values yield
a primitive string first. No invocation of valueOf is present in the
successful read, even for an observer that implements both methods.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.CoerceOption
open Options (Field ascii)
open Values (Number Text)

open Options (Step Decision)

inductive Error where
  | type | range
  deriving Repr, Lean.ToExpr, DecidableEq

def fault : Sample → Error
  | .symbol => .type
  | _ => .range

inductive Stops (display : Bool) (f : Field) : Completion Text → Error → Prop where
  | symbol : Stops display f .typeError .type
  | bad {x} : Options.read display x f = Decision.outOfRange → Stops display f (.normal x) .range

variable {p : Plan} {b : Bag} {f : Family} {x : Text} {sample : Sample}

theorem stops {display : Bool} {k : Field} (ok : rejected display k x sample = true) :
    Stops display k (sample.completion x) (fault sample) := by
  cases sample
  case symbol => exact .symbol
  all_goals
    exact .bad (of_decide_eq_true ok)

structure Failed (p : Plan) (b : Bag) (x : Text) (s : Sample) : Prop where
  prefixReads : Before b s x p.kind p.before
  observed : Effects b x s
  abrupt : Stops (decide (p.kind = .display)) b.field (s.completion x) (fault s)

private theorem atSample {xs : List Sample} {test : Sample → Bool}
    (all : xs.all test = true) (mem : sample ∈ xs) : test sample = true := by
  induction mem with
  | head => rw [List.all_cons,Bool.and_eq_true] at all; exact all.1
  | tail _ _ ih => rw [List.all_cons,Bool.and_eq_true] at all; exact ih all.2

theorem failed (ok : Valid p f b x) (mem : sample ∈ negatives) : Failed p b x sample := by
  have bad := atSample ok.errors mem
  exact ⟨before ok.earlier _ _,effects b ok.text _,stops bad⟩

inductive After (b : Bag) (x : Text) (k : Options.Kind) : List Step → Prop where
  | nil : After b x k []
  | get {f rest : _} : Seen b .observer x Sample.observer.trace f →
      (Step.get f).check k (b.lookup x) = Decision.next →
      After b x k rest → After b x k (.get f :: rest)
  | validate {f g rest : _} : (Step.validate f g).check k (b.lookup x) = Decision.next →
      After b x k rest → After b x k (.validate f g :: rest)

structure Accepted (p : Plan) (b : Bag) (x : Text) : Prop where
  prefixReads : Before b .observer x p.kind p.before
  observed : Effects b x .observer
  key : b.lookup x b.field = some x
  accepted : Options.read (decide (p.kind = .display)) x b.field = Decision.next
  postReads : After b x p.kind p.after
  trace : Sample.observer.trace = [.read .string,.invoke .string]

theorem accepted (ok : Valid p f b x) : Accepted p b x := by
  refine ⟨before ok.earlier _ _,effects b ok.text _,?_,ok.field,?_,rfl⟩
  · rw [Bag.lookup,ite_eq_left rfl]
  have rest := ok.later
  generalize p.after = steps at rest ⊢
  induction steps with
  | nil => exact .nil
  | cons s ss ih =>
    rw [List.all_cons,Bool.and_eq_true] at rest
    have ready := of_decide_eq_true rest.1
    cases s with
    | get => exact .get (seen _ _ _ _ _) ready (ih rest.2)
    | validate => exact .validate ready (ih rest.2)

end JsProof.Objects.Temporal.CoerceOption

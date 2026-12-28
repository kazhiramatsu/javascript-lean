import ObjectTemporalCoerceOptionBag

/-!
Factor the option read list at the tested field. Reads on the prefix
cannot inspect that field. Any validation of a unit group occurs only
after ToString returns an accepted value. Invalid conversions terminate
at the field and have no suffix derivation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.CoerceOption
open Options (Field ascii)
open Values (Number Text)

open Options (Step Kind Decision)
variable {b : Bag} {f : Family} {kind : Options.Kind} {x : Text} {sample : Sample}

def rejected (display : Bool) (field : Field) (x : Text) (sample : Sample) :=
  match sample.completion x with
  | .typeError => true
  | .normal v => decide (Options.read display v field = Decision.outOfRange)
  | _ => false

def negatives : List Sample := [.null,.yes,.no,.symbol,.number,.big,.plain]

structure Plan where
  kind : Options.Kind
  before : List Step
  after : List Step
  deriving Lean.ToExpr

def clear (b : Bag) (kind : Options.Kind) (s : Step) :=
  match s with
  | .get k => decide (k ≠ b.field ∧ s.check kind b.fixed = Decision.next)
  | _ => false

def Plan.valid (p : Plan) (f : Family) (b : Bag) (x : Text) :=
  b.valid && Strings.allowed x &&
  decide (Options.readOrder p.kind f = some (p.before ++ .get b.field :: p.after)) &&
  p.before.all (clear b p.kind) &&
  decide (Options.read (decide (p.kind = .display)) x b.field = Decision.next) &&
  p.after.all (fun s => decide (s.check p.kind (b.lookup x) = Decision.next)) &&
  negatives.all (rejected (decide (p.kind = .display)) b.field x)

structure Valid (p : Plan) (f : Family) (b : Bag) (x : Text) : Prop where
  unique : b.valid = true
  text : Strings.allowed x = true
  ordered : Options.readOrder p.kind f = some (p.before ++ .get b.field :: p.after)
  earlier : p.before.all (clear b p.kind) = true
  field : Options.read (decide (p.kind = .display)) x b.field = Decision.next
  later : p.after.all (fun s => decide (s.check p.kind (b.lookup x) = Decision.next)) = true
  errors : negatives.all (rejected (decide (p.kind = .display)) b.field x) = true

theorem valid {p : Plan} (h : p.valid f b x = true) : Valid p f b x := by
  simp only [Plan.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨distinct,ok⟩,order⟩,pre⟩,main⟩,post⟩,errors⟩ := h
  exact ⟨distinct,ok,order,pre,main,post,errors⟩

inductive Before (b : Bag) (sample : Sample) (x : Text) (k : Options.Kind) : List Step → Prop where
  | nil : Before b sample x k []
  | cons {f rest : _} : Seen b sample x [] f → f ≠ b.field →
      (Step.get f).check k b.fixed = Decision.next → Before b sample x k rest →
      Before b sample x k (.get f :: rest)

theorem before {steps : List Step} (ok : steps.all (clear b kind) = true) (sample : Sample) (x : Text) :
    Before b sample x kind steps := by
  induction steps with
  | nil => exact .nil
  | cons s ss ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases s with
    | validate => cases ok.1
    | get f =>
      have pass := of_decide_eq_true ok.1
      exact .cons (seen b sample x [] f) pass.1 pass.2 (ih ok.2)

def Effects (b : Bag) (x : Text) (s : Sample) :=
  Seen b s x [] b.field ∧ readValue b s b.field = s.value ∧
  Converts (literal b s) x s []

theorem effects (b : Bag) (ok : Strings.allowed x = true) (s : Sample) : Effects b x s :=
  ⟨seen _ _ _ _ _,by rw [readValue,ite_eq_left rfl],converts _ _ ok _ _⟩

end JsProof.Objects.Temporal.CoerceOption

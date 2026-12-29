import Test262PrototypeGuardsTrial

set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeGuards
open Objects
open DescriptorScripts (Modes)
open Values (Datum Number)
open PrototypeGlobals (key initial invoke ordinaryCall)

inductive Wanted where
  | value (d : Datum)
  | throws
  deriving Repr, Lean.ToExpr

inductive Program where
  | metadata (m : Metadata) (fields : Fields)
  | readonly (owner : Owner) (wanted : Wanted)
  | locked (owner : Owner) (status finalOwn : Bool)
  | hidden (owner : Owner) (visible : Bool) (start finish : Nat)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .hidden .. => false
  | _ => true

def outcome (c : Owner) (w : Wanted) : Bool :=
  match w,ordinaryCall withTrial (some c.id,.object c.prototype) [] with
  | .value d,some (.normal v,_) => Properties.same v (.primitive d)
  | .throws,some (.typeError,_) => true
  | _,_ => false

def Wanted.result : Wanted → Objects.Completion Objects.Value
  | .value d => .normal (.primitive d)
  | .throws => .typeError

theorem outcome_iff {c : Owner} {w : Wanted} :
    outcome c w = true ↔
      ordinaryCall withTrial (some c.id,.object c.prototype) [] = some (w.result,withTrial) := by
  cases c with
  | object =>
    cases w with
    | throws => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | value d =>
      change false = true ↔ some (Objects.Completion.typeError,withTrial) =
        some (Objects.Completion.normal (Objects.Value.primitive d),withTrial)
      constructor <;> intro h <;> cases h
  | function =>
    cases w with
    | throws =>
      change false = true ↔ some (Objects.Completion.normal Objects.Value.undef,withTrial) =
        some (Objects.Completion.typeError,withTrial)
      constructor <;> intro h <;> cases h
    | value d =>
      constructor
      · intro yes
        have eq := (Properties.same_iff Objects.Value.undef (.primitive d)).mp yes
        cases eq
        rfl
      · intro ok
        change some (Objects.Completion.normal Objects.Value.undef,withTrial) =
          some (Objects.Completion.normal (Objects.Value.primitive d),withTrial) at ok
        cases ok
        rfl

def check (_ : Modes) (helper : Bool) (p : Program) :=
  (p.helper == helper) && match p with
    | .metadata m fields => fields.agrees m
    | .readonly c w => outcome c w
    | .locked _ status finalOwn => !status && finalOwn
    | .hidden _ visible start finish =>
      !visible && Properties.same (.primitive (.number (.ofNat start)))
        (.primitive (.number (.ofNat finish)))

def Verified (helper : Bool) (p : Program) : Prop :=
  p.helper = helper ∧ match p with
  | .metadata m fields => fields.Matches m ∧
      ∃ final, Properties.Probed invoke initial PrototypeGlobals.parent m.key m.value m.trial false final
  | .readonly c w =>
    Properties.WriteProbe invoke withTrial c.id prototypeKey (.object c.prototype)
      (.object trialId) false withTrial ∧
    Objects.Get invoke withTrial c.id prototypeKey (.object c.id) 1
      (.normal (.object c.prototype),withTrial) ∧
    ordinaryCall withTrial (some c.id,.object c.prototype) [] = some (w.result,withTrial)
  | .locked c status finalOwn =>
    Fixed initial c.id prototypeKey (.object c.prototype) ∧
    Refuses initial c.id prototypeKey ∧ status = false ∧ finalOwn = true
  | .hidden c visible start finish =>
    Fixed initial c.id prototypeKey (.object c.prototype) ∧
    ¬ Properties.Enumerates initial c.id prototypeKey ∧
    visible = false ∧ Number.ofNat start = Number.ofNat finish

theorem verified {m : Modes} {helper : Bool} {p : Program}
    (accepted : check m helper p = true) : Verified helper p := by
  obtain ⟨kind,ok⟩ := Bool.and_eq_true_iff.mp accepted
  refine ⟨eq_of_beq kind,?_⟩
  cases p with
  | metadata field fields => exact ⟨agrees_iff.mp ok,probe field⟩
  | readonly c w =>
    exact ⟨(write_unchanged c).1,(write_unchanged c).2,outcome_iff.mp ok⟩
  | locked c status finalOwn =>
    obtain ⟨failed,own⟩ := Bool.and_eq_true_iff.mp ok
    rw [Bool.not_eq_true'] at failed
    exact ⟨fixed c,refuses (fixed c),failed,own⟩
  | hidden c visible start finish =>
    obtain ⟨absent,equal⟩ := Bool.and_eq_true_iff.mp ok
    rw [Bool.not_eq_true'] at absent
    have same := (Properties.same_iff _ _).mp equal
    exact ⟨fixed c,hidden (fixed c),absent,Datum.number.inj (Objects.Value.primitive.inj same)⟩

end JsProof.Test262.PrototypeGuards

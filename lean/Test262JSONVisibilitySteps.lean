import Test262JSONVisibilityWorld

/-! Reset the visited flag before each parse, carry the mutated object
graph to the next call, and check all assertions in sequence. Accepted
inputs must actually install each proxy on the original root. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONVisibility
open Objects
open Values (Text)
open GeneratorMeta (Store V)
open JSONTrap (State)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

abbrev CallsSeen := List (ObjectId × Text)

def seen (key : Text) : CallsSeen → Bool
  | [] => false
  | (_,k) :: more => if k = key then true else seen key more

theorem seen_iff (key : Text) (calls : CallsSeen) :
    seen key calls = true ↔ ∃ i, (i,key) ∈ calls := by
  induction calls with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨i,h⟩; cases h
  | cons entry tail ih =>
    obtain ⟨i,k⟩ := entry
    rw [seen]
    by_cases eq : k = key
    · subst k
      rw [ite_eq_left rfl]
      exact ⟨fun _ => ⟨i,.head _⟩,fun _ => rfl⟩
    · rw [ite_eq_right eq,ih]
      constructor
      · rintro ⟨j,h⟩; exact ⟨j,.tail _ h⟩
      · rintro ⟨j,h⟩
        cases h with
        | head => exact False.elim (eq rfl)
        | tail _ mem => exact ⟨j,mem⟩

def present (field : Text) (s : State) : Bool :=
  (s.node 2).any fun o =>
    (o.own (.string field)).isSome &&
    (s.node arrayId).any fun a =>
      (a.own (.string field)).isSome && decide (Arrays.lengthOf a = some (0,true))

def attached (step : Step) (s : State) (root : V) : Bool :=
  match root with
  | .object i =>
    (s.node i).any fun o =>
      decide (o.own (Assign.indexKey step.slot) = some (.fresh (.object step.target.id)))
  | _ => false

def checkOne (field : Text) (step : Step) (live : Store) : Option Store := do
  let (v,input) ← JSONLive.parse live step.input
  let (.normal returned,s) ← Reviver.start (world step input) 64 .es2025 0
    (JSONReviver.initial input {}) v | none
  guard (decide (returned = v))
  guard (present field s)
  guard (attached step s v)
  guard (decide (seen field s.extra.returns = step.expected))
  return ⟨s.nodes,()⟩

def Ran (field : Text) (step : Step) (live next : Store) :=
  ∃ v input s, JSONGrammar.Valid step.input ∧ JSONAmbient.Actual live step.input v input ∧
    Reviver.Both (world step input) 64 0 (JSONReviver.initial input {}) v (.normal v,s) ∧
    present field s = true ∧ attached step s v = true ∧
    (step.expected = true ↔ ∃ i, (i,field) ∈ s.extra.returns) ∧ next.nodes = s.nodes

theorem ran {field step live next} (ok : checkOne field step live = some next) :
    Ran field step live next := by
  unfold checkOne at ok
  obtain ⟨⟨v,input⟩,parsed,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨c,s⟩,run,ok⟩ := bind_some_iff.mp ok
  cases c with
  | typeError | throwValue => cases ok
  | normal returned =>
    obtain ⟨_,eq,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,present,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,root,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,seenAll,ok⟩ := bind_some_iff.mp ok
    cases ok
    cases of_decide_eq_true (acceptedGuard eq)
    obtain ⟨valid,actual⟩ := JSONLive.parsed parsed
    refine ⟨_,_,s,valid,actual,(Reviver.both_iff (independent step input)).mp run,
      acceptedGuard present,acceptedGuard root,?_,rfl⟩
    rw [← of_decide_eq_true (acceptedGuard seenAll)]
    exact seen_iff _ _

def run (field : Text) : Store → List Step → Bool
  | _,[] => true
  | h,q::tail => (checkOne field q h).any fun t => run field t tail

inductive Sequence (field : Text) : Store → List Step → Prop where
  | nil : Sequence field h []
  | cons : Ran field step h t → Sequence field t tail → Sequence field h (step :: tail)

theorem sequence_ok {field h steps} (ok : run field h steps = true) : Sequence field h steps := by
  induction steps generalizing h with
  | nil => exact .nil
  | cons step tail ih =>
    rw [run] at ok
    cases one : checkOne field step h with
    | none => rw [one] at ok; cases ok
    | some t =>
      rw [one] at ok
      exact .cons (ran one) (ih ok)

def check (p : Program) := (init p).any fun h => run p.field h p.steps

def Verified (p : Program) := ∃ live, Ready p live ∧ Sequence p.field live p.steps

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases start : init p with
  | none => rw [start] at ok; cases ok
  | some h =>
    rw [start] at ok
    exact ⟨h,ready start,sequence_ok ok⟩

end JsProof.Test262.JSONVisibility

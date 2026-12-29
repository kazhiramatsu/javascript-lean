import Test262ReflectDataObserve

set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectData
open DescriptorScripts (Store)

def perform (strict : Bool) (support : Support) (h : Store) : Command → Option Store
  | .setup s => DescriptorScripts.step strict (support == Support.property) h s
  | .invoke use m args => (invoke h m args).bind (observe use)
  | .own obj k e => own h obj k e
  | .freeze name => freeze h name
  | .keys x names => do
    guard (decide (support = Support.compare))
    keys h x names

def Performed (strict : Bool) (support : Support) (h : Store) (c : Command) (t : Store) :=
  match c with
  | .setup s => DescriptorScripts.Acts strict (support == Support.property) h s t
  | .invoke use m args => ∃ pair, Invoked h m args pair ∧ observe use pair = some t
  | .own obj k e => own h obj k e = some t
  | .freeze name => freeze h name = some t
  | .keys x names => support = Support.compare ∧ keys h x names = some t

section
variable {strict : Bool} {support : Support} {h t : Store} {c : Command}

theorem perform_iff : perform strict support h c = some t ↔ Performed strict support h c t := by
  cases c with
  | setup => exact DescriptorScripts.step_iff
  | invoke =>
    refine Objects.Assign.bind_some_iff.trans ?_
    exact exists_congr fun _ => and_congr invoke_iff Iff.rfl
  | keys => exact DescriptorScripts.guard_then.trans (and_congr decide_eq_true_eq.to_iff Iff.rfl)
  | _ => exact Iff.rfl

def step (strict : Bool) (support : Support) (h : Store) (c : Command) : Option Store := do
  let t ← perform strict support h c
  guard (!t.extra.invalid)
  return t

def Step (strict : Bool) (support : Support) (h : Store) (c : Command) (t : Store) : Prop :=
  Performed strict support h c t ∧ t.extra.invalid = false

theorem step_iff : step strict support h c = some t ↔ Step strict support h c t := by
  constructor
  · intro ok
    obtain ⟨s,first,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨clean,eq⟩ := DescriptorScripts.guard_then.mp rest
    cases eq
    exact ⟨perform_iff.mp first,(Bool.not_eq_true' _).mp clean⟩
  · rintro ⟨done,clean⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨t,perform_iff.mpr done,
      DescriptorScripts.guard_then.mpr ⟨(Bool.not_eq_true' _).mpr clean,rfl⟩⟩

end

def run (strict : Bool) (support : Support) : Store → List Command → Option Store
  | h,[] => some h
  | h,c::cs => do run strict support (← step strict support h c) cs

inductive Steps (strict : Bool) (support : Support) : Store → List Command → Store → Prop where
  | nil : Steps strict support h [] h
  | more : Step strict support h c t → Steps strict support t cs u → Steps strict support h (c::cs) u

theorem run_iff {strict : Bool} {support : Support} {h t : Store} {p : List Command} :
    run strict support h p = some t ↔ Steps strict support h p t := by
  induction p generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .nil
    · intro ok;cases ok;rfl
  | cons c cs ih =>
    constructor
    · intro ok
      obtain ⟨u,first,rest⟩ := Objects.Assign.bind_some_iff.mp ok
      exact .more (step_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with
      | more first rest => exact Objects.Assign.bind_some_iff.mpr ⟨_,step_iff.mpr first,ih.mpr rest⟩

end JsProof.Test262.ReflectData

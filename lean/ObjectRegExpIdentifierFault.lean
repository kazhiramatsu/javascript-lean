import ObjectRegExpIdentifier

/-! A sufficient obstruction at the start of a constructor pattern.
Require a closing angle bracket, an unambiguous group opener, and a
decoded name. Failure to decode proves no early error. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpIdentifier
open Values (Text)

def before : Text → Option (Text × Text)
  | [] => none
  | c :: cs =>
    if c = 62 then some ([],cs)
    else do
      let (name,rest) ← before cs
      return (c :: name,rest)

theorem before_exact (h : before input = some (name,rest)) :
    input = name ++ (62 :: rest) ∧ 62 ∉ name := by
  induction input generalizing name with
  | nil => cases h
  | cons c cs ih =>
    rw [before] at h
    split at h
    next eq =>
      cases h
      exact ⟨by cases eq;rfl,fun mem => nomatch mem⟩
    next ne =>
      cases step : before cs with
      | none => rw [step] at h;cases h
      | some p =>
        obtain ⟨head,tail⟩ := p
        rw [step] at h
        cases h
        obtain ⟨splitAt,clean⟩ := ih step
        refine ⟨congrArg (c :: ·) splitAt,?_⟩
        intro mem
        cases mem with
        | head => exact ne rfl
        | tail _ mem => exact clean mem

def opener (raw : Text) : Prop := raw.head? ≠ some 61 ∧ raw.head? ≠ some 33

instance (raw : Text) : Decidable (opener raw) := by unfold opener;infer_instance

def prefixName : Text → Option Text
  | 40 :: 63 :: 60 :: rest => do
    let (raw,_) ← before rest
    guard (opener raw)
    return raw
  | _ => none

def Starts (s name : Text) :=
  ∃ tail, s = 40 :: 63 :: 60 :: (name ++ (62 :: tail)) ∧ 62 ∉ name ∧ opener name

theorem starts (h : prefixName s = some name) : Starts s name := by
  unfold prefixName at h
  split at h
  next suffix =>
    cases found : before suffix with
    | none => rw [found] at h;cases h
    | some p =>
      obtain ⟨head,rest⟩ := p
      rw [found] at h
      dsimp only [Bind.bind,Option.bind] at h
      by_cases ok : opener head
      · have eq : head = name := by
          simp only [guard,ok,ite_true] at h
          exact Option.some.inj h
        subst name
        obtain ⟨part,clean⟩ := before_exact found
        rw [part]
        exact ⟨rest,rfl,clean,ok⟩
      · simp only [guard,ok,ite_false] at h
        cases h
  next => cases h

def invalid (s f : Text) :=
  if f = [] ∨ f = [117] then
    match prefixName s with
    | some name => match points true name.length name with
      | some ps => !valid ps
      | none => false
    | none => false
  else false

def Rejected (s f : Text) :=
  (f = [] ∨ f = [117]) ∧ ∃ name ps, Starts s name ∧ Spells true name.length name ps ∧
    ¬ Admissible ps ∧ ∀ key, ¬ Denotes true name key

theorem rejected (bad : invalid s f = true) : Rejected s f := by
  rw [invalid] at bad
  split at bad
  next flags =>
    split at bad
    next name found =>
      split at bad
      next ps exactName =>
        have spelled := points_iff.mp exactName
        have no : ¬ Admissible ps := by
          intro a
          rw [valid_iff.mpr a] at bad
          cases bad
        refine ⟨flags,name,ps,starts found,spelled,no,?_⟩
        rintro _ ⟨qs,sameName,ok,_⟩
        exact no (sameName.unique spelled ▸ ok)
      next => cases bad
    next => cases bad
  next => cases bad

end JsProof.Objects.RegExpIdentifier

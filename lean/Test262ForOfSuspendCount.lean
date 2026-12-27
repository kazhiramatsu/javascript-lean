import Test262ForOfSuspendMachine

/-!
An independent flattened sequence describes the future values at
every suspension. One next call consumes one value or terminates.
A direct yield produces n values. A delegate restarted for each
outer value produces n squared. One additional call observes done.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Suspend
def emit (p : Code) : List Scalar → List Scalar
  | [] => []
  | _ :: xs => p.before :: (p.more ++ emit p xs)

def remaining (p : Code) : Control → List Scalar
  | .ready xs => emit p xs
  | .suspended _ xs inner => inner ++ emit p xs
  | .completed => []

def width (p : Code) := p.more.length+1

theorem emitted_length (p : Code) (xs : List Scalar) :
    (emit p xs).length = xs.length * width p := by
  induction xs with
  | nil => change 0 = 0 * width p; rw [Nat.zero_mul]
  | cons x xs ih =>
    rw [emit,List.length,List.length_append,ih,List.length,Nat.succ_mul,
      Nat.add_comm p.more.length, Nat.add_assoc]
    rfl

theorem delegated (p : Code) (yes : p.star = true) :
    (remaining p p.start.status).length = p.values.length * p.values.length := by
  change (emit p p.values).length = _
  rw [emitted_length,width,Code.more,yes,ite_eq_left rfl]
  rfl

theorem direct (p : Code) (no : p.star = false) :
    (remaining p p.start.status).length = p.values.length := by
  change (emit p p.values).length = _
  rw [emitted_length,width,Code.more,no]
  exact Nat.mul_one _

def Corresponds (p : Code) (s : State) : Pull × State → Prop
  | (.done,t) => remaining p s.status = [] ∧ t.status = .completed
  | (.item x,t) => remaining p s.status = x :: remaining p t.status
  | (.failed _,_) => False

theorem advances (p : Code) (s : State) : Corresponds p s (resume p s) := by
  cases s with
  | mk status marks trace =>
    cases status with
    | ready xs => cases xs with
      | nil => exact ⟨rfl,rfl⟩
      | cons => rfl
    | completed => exact ⟨rfl,rfl⟩
    | suspended x xs inner =>
      cases inner with
      | cons => rfl
      | nil =>
        cases xs with
        | nil => exact ⟨rfl,rfl⟩
        | cons => rfl

def drain (p : Code) : Nat → State → Option (List Scalar × State)
  | 0,_ => none
  | n+1,s => do
    match resume p s with
    | (.failed _,_) => none
    | (.done,t) => pure ([],t)
    | (.item x,t) =>
      let (xs,u) ← drain p n t
      pure (x :: xs,u)

theorem drain_iff (p : Code) (s : State) (n : Nat) :
    (∃ out, drain p n s = some out) ↔ (remaining p s.status).length < n := by
  induction n generalizing s with
  | zero =>
    constructor
    · rintro ⟨_,bad⟩; cases bad
    · intro bad; exact False.elim (Nat.not_lt_zero _ bad)
  | succ n ih =>
    have shape := advances p s
    cases step : resume p s with
    | mk result t =>
      rw [step] at shape
      cases result with
      | failed => cases shape
      | done =>
        obtain ⟨empty,_⟩ := shape
        rw [empty]
        constructor
        · intro _; exact Nat.succ_pos _
        · intro _
          refine ⟨([],t),?_⟩
          rw [drain,step]
          rfl
      | item x =>
        change remaining p s.status = x :: remaining p t.status at shape
        rw [shape,List.length,Nat.succ_lt_succ_iff,← ih t]
        constructor
        · rintro ⟨out,h⟩
          rw [drain,step] at h
          obtain ⟨pair,ok,_⟩ := GeneratorMeta.unpack h
          exact ⟨pair,ok⟩
        · rintro ⟨⟨xs,z⟩,h⟩
          refine ⟨(x :: xs,z),?_⟩
          rw [drain,step]
          exact GeneratorMeta.repack h rfl

theorem drained {p n s xs t} (ok : drain p n s = some (xs,t)) :
    xs = remaining p s.status ∧ t.status = .completed ∧ resume p t = (.done,t) := by
  induction n generalizing s xs with
  | zero => cases ok
  | succ n ih =>
    rw [drain] at ok
    have shape := advances p s
    cases step : resume p s with
    | mk result u =>
      rw [step] at shape ok
      cases result with
      | failed => cases ok
      | done =>
        cases ok
        obtain ⟨empty,done⟩ := shape
        exact ⟨empty.symm,done,by rw [resume,done]⟩
      | item x =>
        change remaining p s.status = x :: remaining p u.status at shape
        obtain ⟨⟨rest,z⟩,ran,eq⟩ := GeneratorMeta.unpack ok
        cases eq
        obtain ⟨values,finished,done⟩ := ih ran
        rw [shape,values]
        exact ⟨rfl,finished,done⟩

theorem exact (p : Code) (calls : Nat) :
    (∃ out, drain p calls p.start = some out) ↔
      (if p.star then p.values.length * p.values.length else p.values.length) < calls := by
  rw [drain_iff]
  cases h : p.star with
  | true => rw [delegated p h,ite_eq_left rfl]
  | false => rw [direct p h]; rfl

end JsProof.Test262.ForOf.Suspend

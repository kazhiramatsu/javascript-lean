import ObjectArrayConcat

/-! Locate the first abrupt operation. Even an abrupt copy may have
committed a prefix within the current spreadable source. Later source
values can be replaced arbitrarily after argument evaluation. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayConcat

variable {S : Type}

def Abrupt (out : Outcome S Value) : Prop :=
  match out.1 with
  | .normal _ => False
  | _ => True

def FailedAction (ops : Ops S) (target : Nat) (h : Heap S) (n : Nat)
    (v : Value) (out : Outcome S Value) (work : Nat) : Prop :=
  ∃ chunk t first job rest prior result,
    select ops h n v = some (.normal chunk,t) ∧
    work = n + chunk.width ∧
    chunk.jobs target n = first ++ job :: rest ∧
    ArrayRange.Steps ops.range t first (.normal (),prior) ∧
    ArrayRange.Action.perform ops.range prior job = some result ∧
    result.1 ≠ .normal () ∧ out = Outcome.map (fun _ => Value.object target) result

def Interrupted (ops : Ops S) (target : Nat) (h : Heap S) (n : Nat)
    (v : Value) (out : Outcome S Value) (work : Nat) : Prop :=
  (work = n ∧ ∃ result, select ops h n v = some result ∧
    out = Outcome.map (fun _ => Value.object target) result) ∨
  FailedAction ops target h n v out work

variable {ops : Ops S} {h t u : Heap S} {target n work : Nat}
  {vs : List Value} {out : Outcome S Value} {v : Value} {chunk : Chunk}

theorem copy_interrupted {result : Outcome S Unit}
    (read : select ops h n v = some (.normal chunk,t))
    (steps : ArrayRange.Steps ops.range t (chunk.jobs target n) result)
    (failed : result.1 ≠ .normal ()) :
    FailedAction ops target h n v (Outcome.map (fun _ => Value.object target) result)
      (n+chunk.width) := by
  obtain ⟨first,job,rest,prior,cut,done,bad⟩ := steps.committed failed
  exact ⟨chunk,t,first,job,rest,prior,result,read,rfl,cut,done,bad,failed,rfl⟩

-- All argument expressions have already been evaluated. A failure is
-- tied either to the final length write or to the earliest failed item.
theorem Visits.first_abrupt (ran : Visits ops target h n vs out work) (bad : Abrupt out) :
    ∃ before start cursor, All ops target h n before start cursor ∧
      ((vs = before ∧ finish ops target start cursor = some out ∧ work = cursor) ∨
        ∃ item after, vs = before ++ item :: after ∧
          Interrupted ops target start cursor item out work ∧
          ∀ replacement, Visits ops target h n (before ++ item :: replacement) out work) := by
  induction ran with
  | done last => exact ⟨[],_,_,.nil,.inl ⟨rfl,last,rfl⟩⟩
  | typeError failure =>
    exact ⟨[],_,_,.nil,.inr ⟨_,_,rfl,.inl ⟨rfl,_,failure,rfl⟩,fun _ => .typeError failure⟩⟩
  | thrown failure =>
    exact ⟨[],_,_,.nil,.inr ⟨_,_,rfl,.inl ⟨rfl,_,failure,rfl⟩,fun _ => .thrown failure⟩⟩
  | failed read written =>
    exact ⟨[],_,_,.nil,.inr ⟨_,_,rfl,.inr (copy_interrupted read written (by intro no; cases no)),
      fun _ => .failed read written⟩⟩
  | raised read written =>
    exact ⟨[],_,_,.nil,.inr ⟨_,_,rfl,.inr (copy_interrupted read written (by intro no; cases no)),
      fun _ => .raised read written⟩⟩
  | more read written _ ih =>
    obtain ⟨before,start,cursor,all,stop⟩ := ih bad
    have seen := selected read
    refine ⟨_ :: before,start,cursor,.cons seen.1 seen.2 written all,?_⟩
    cases stop with
    | inl terminal =>
      obtain ⟨same,last,cost⟩ := terminal
      exact .inl ⟨congrArg (List.cons _) same,last,cost⟩
    | inr failed =>
      obtain ⟨item,after,same,why,unread⟩ := failed
      exact .inr ⟨item,after,congrArg (List.cons _) same,why,
        fun suffix => .more read written (unread suffix)⟩

theorem finish_typeError
    (fault : ops.range.edit.put h target Assign.lengthKey (ArrayCallback.indexValue n) =
      some (.typeError,t)) : finish ops target h n = some (.typeError,t) := by
  rw [finish,fault]
  rfl

theorem finish_throws {e : Value}
    (fault : ops.range.edit.put h target Assign.lengthKey (ArrayCallback.indexValue n) =
      some (.throwValue e,t)) : finish ops target h n = some (.throwValue e,t) := by
  rw [finish,fault]
  rfl

end JsProof.Objects.ArrayConcat

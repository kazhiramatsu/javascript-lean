import Test262PromiseExecutorCells

/-!
A constructor succeeds exactly when the final executor call supplies two functions and every earlier call supplied undefined in both positions. Boundary gives an independent characterization of the completed prefix in either error phase and suffices to reconstruct the evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseExecutor
def inputs : Body → List Cells
  | [] => []
  | .append _ :: xs => inputs xs
  | .invoke args :: xs => args.cells :: inputs xs

def marks : Body → Values.Text
  | [] => []
  | .append text :: xs => text ++ marks xs
  | .invoke _ :: xs => marks xs

def Ready : List Cells → Prop
  | [] => False
  | [c] => c.callable = true
  | c::d::xs => c.vacant = true ∧ Ready (d::xs)

theorem accepts_from (s : Snapshot) (xs : Body) :
    (runBody s xs).error = none ↔ Ready (s.cells :: inputs xs) := by
  induction xs generalizing s with
  | nil => exact s.cells.well_formed
  | cons op xs ih =>
    cases op with
    | append text => exact ih (s.append text)
    | invoke a =>
      change (runBody s (.invoke a::xs)).error = none ↔
        s.cells.vacant = true ∧ Ready (a.cells :: inputs xs)
      rw [runBody,← s.cells.writable]
      cases h : s.cells.guardWrite with
      | none =>
        exact ⟨fun ok => ⟨rfl,(ih (s.store a)).mp ok⟩,
          fun ok => (ih (s.store a)).mpr ok.2⟩
      | some f =>
        constructor
        · intro ok; cases ok
        · intro ok; cases ok.1

theorem accepts (xs : Body) :
    (runBody {} xs).error = none ↔ Ready (inputs xs) := by
  rw [accepts_from]
  cases inputs xs with
  | nil => exact ⟨(fun h => by cases h),False.elim⟩
  | cons => exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩

def commit (s : Snapshot) : Body → Snapshot
  | [] => s
  | .append text :: xs => commit (s.append text) xs
  | .invoke args :: xs => commit (s.store args) xs

def Writable (s : Snapshot) : Body → Prop
  | [] => True
  | .append text :: xs => Writable (s.append text) xs
  | .invoke args :: xs => s.cells.vacant = true ∧ Writable (s.store args) xs

theorem committed_marks (s : Snapshot) (xs : Body) :
    (commit s xs).checkpoint = s.checkpoint ++ marks xs := by
  induction xs generalizing s with
  | nil => exact (List.append_nil _).symm
  | cons op xs ih =>
    cases op with
    | append text =>
      rw [commit,ih]
      exact List.append_assoc _ _ _
    | invoke args => exact ih (s.store args)

def Boundary (s : Snapshot) (xs : Body) (r : Completion) : Prop :=
  Writable s xs ∧ r = (commit s xs).finish ∨
  ∃ prior arg later f, xs = prior ++ (.invoke arg :: later) ∧ Writable s prior ∧
    (commit s prior).cells.guardWrite = some f ∧ r = (commit s prior).interrupt arg f

theorem Evaluate.boundary {s : Snapshot} {xs : Body} {r : Completion} (ok : Evaluate s xs r) :
    Boundary s xs r := by
  induction ok with
  | done => exact .inl ⟨trivial,rfl⟩
  | @append s text _ _ _ ih =>
    rcases ih with h | ⟨pre,arg,rest,f,rfl,prior,error,result⟩
    · exact .inl h
    · exact .inr ⟨.append text::pre,arg,rest,f,rfl,prior,error,result⟩
  | @provided s a _ _ empty _ ih =>
    rcases ih with ⟨live,result⟩ | ⟨pre,arg,rest,f,rfl,prior,error,result⟩
    · exact .inl ⟨⟨empty,live⟩,result⟩
    · exact .inr ⟨.invoke a::pre,arg,rest,f,rfl,⟨empty,prior⟩,error,result⟩
  | early a rest err => exact .inr ⟨[],a,rest,_,rfl,trivial,err,rfl⟩

theorem through_prefix (s : Snapshot) (xs rest : Body) (ok : Writable s xs) :
    runBody s (xs ++ rest) = runBody (commit s xs) rest := by
  induction xs generalizing s with
  | nil => rfl
  | cons op xs ih =>
    cases op with
    | append text => exact ih (s.append text) ok
    | invoke a =>
      rw [List.cons_append,runBody,s.cells.writable.mpr ok.1]
      exact ih _ ok.2

theorem boundary_iff (s : Snapshot) (xs : Body) (r : Completion) :
    Boundary s xs r ↔ Evaluate s xs r := by
  constructor
  · intro h
    apply (runBody_iff s xs r).mp
    rcases h with ⟨live,rfl⟩ | ⟨pre,arg,rest,f,rfl,prior,error,rfl⟩
    · have done := through_prefix s xs [] live
      rw [List.append_nil] at done
      exact done
    · rw [through_prefix _ _ _ prior,runBody,error]
  · exact Evaluate.boundary

theorem full_effect {s : Snapshot} {xs : Body} {r : Completion} (ok : Evaluate s xs r)
    (finished : ∀ f, r.error = some f → f.during = false) :
    r.state.checkpoint = s.checkpoint ++ marks xs ∧
    r.error = r.state.cells.validate ∧ Writable s xs := by
  rcases ok.boundary with ⟨live,rfl⟩ | ⟨_,_,_,f,_,_,fail,rfl⟩
  · exact ⟨committed_marks _ _,rfl,live⟩
  · have bad := (Cells.early fail).symm.trans (finished f rfl)
    cases bad

theorem early_effect {s : Snapshot} {xs : Body} {r : Completion} {f : Failure}
    (ok : Evaluate s xs r) (failure : r.error = some f) (early : f.during = true) :
    ∃ pre arg rest, xs = pre ++ (.invoke arg :: rest) ∧ Writable s pre ∧
      (commit s pre).cells.guardWrite = some f ∧ r.state.cells = (commit s pre).cells ∧
      r.state.checkpoint = s.checkpoint ++ marks pre ∧
      r.state.invoked = (commit s pre).invoked ++ [arg] := by
  rcases ok.boundary with ⟨_,rfl⟩ | ⟨pre,arg,rest,err,rfl,live,bad,rfl⟩
  · have late := Cells.late (c := (commit s xs).cells) failure
    cases early.symm.trans late
  · have eq : err = f := Option.some.inj failure
    subst err
    exact ⟨pre,arg,rest,rfl,live,bad,rfl,committed_marks _ _,rfl⟩

end JsProof.Test262.PromiseExecutor

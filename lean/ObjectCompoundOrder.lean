import ObjectCompound

/-!
Consequences of §13.15.2. These statements quantify over all stores,
including writes or throws made before a later stage fails.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Compound
open Values

variable {S L R : Type} {a : Actions S L R} {op : Operator}
  {h t u s w z : Heap S} {left : L} {r : R} {b : Binary}
  {old arg value err : Value}

theorem short_circuit_exact {out : Outcome S Value}
    (resolved : a.resolve h = some (.normal left,t))
    (got : a.read t left = some (.normal (r,old),u)) (short : op.skip old = true) :
    Executes a op h out ↔ out = (.normal old,u) :=
  ⟨fun p => p.unique (run_iff.mp (short_circuit resolved got short)),
   fun eq => eq.symm ▸ run_iff.mp (short_circuit resolved got short)⟩

theorem lhs_failed (bad : a.resolve h = some (.throwValue err,t)) :
    run a op h = some (.throwValue err,t) :=
  run_iff.mpr (.thrown bad)

theorem read_failed (resolved : a.resolve h = some (.normal left,t))
    (bad : a.read t left = some (.typeError,u)) :
    run a op h = some (.typeError,u) :=
  run_iff.mpr (.normal resolved (.failed bad))

theorem conversion_failed (resolved : a.resolve h = some (.normal left,t))
    (got : a.read t left = some (.normal (r,old),u))
    (right : a.rhs u none = some (.normal arg,s))
    (bad : a.apply s b old arg = some (.throwValue err,w)) :
    run a (.binary b) h = some (.throwValue err,w) :=
  run_iff.mpr (.normal resolved (.normal got (.eval rfl (.normal right (.thrown bad)))))

theorem write_failed (resolved : a.resolve h = some (.normal left,t))
    (got : a.read t left = some (.normal (r,old),u))
    (right : a.rhs u none = some (.normal arg,s))
    (applied : a.apply s b old arg = some (.normal value,w))
    (failed : a.write w r value = some (.typeError,z)) :
    run a (.binary b) h = some (.typeError,z) :=
  run_iff.mpr (.normal resolved (.normal got
    (.eval rfl (.normal right (.normal applied (.failed failed))))))

theorem binary_iff :
    Executes a (.binary b) h (.normal value,t) ↔
    ∃ l x ref before y right z w,
      a.resolve h = some (.normal l,x) ∧ a.read x l = some (.normal (ref,before),y) ∧
      a.rhs y none = some (.normal right,z) ∧ a.apply z b before right = some (.normal value,w) ∧
      a.write w ref value = some (.normal (),t) := by
  refine ⟨binary_success, ?_⟩
  rintro ⟨_,_,_,_,_,_,_,_,lhs,get,rhs,applied,write⟩
  exact .normal lhs (.normal get (.eval rfl (.normal rhs (.normal applied (.normal write rfl)))))

def Operator.logical : Operator → Bool
  | .binary _ => false
  | _ => true

theorem logical_iff (logical : op.logical = true) :
    Executes a op h (.normal value,t) ↔
      ∃ l x ref before y,
        a.resolve h = some (.normal l,x) ∧ a.read x l = some (.normal (ref,before),y) ∧
        ((op.skip before = true ∧ before = value ∧ y = t) ∨
         (op.skip before = false ∧ ∃ z,
           a.rhs y (name a ref op) = some (.normal value,z) ∧
           a.write z ref value = some (.normal (),t))) := by
  have eq : ∀ (p : R) (before rhs : Value) (z : Heap S),
      Updated a op z p before rhs = Stored a z p rhs := by
    cases op <;> first | cases logical | skip
    all_goals intros; rfl
  constructor
  · intro pr
    cases pr with
    | normal lhs rest =>
      cases rest with
      | normal get next =>
        cases next with
        | short skip => exact ⟨_,_,_,_,_,lhs,get,.inl ⟨skip,rfl,rfl⟩⟩
        | eval no rhs =>
          cases rhs with
          | normal right updated =>
            rw [eq] at updated
            cases updated with
            | normal write result =>
              cases result
              exact ⟨_,_,_,_,_,lhs,get,.inr ⟨no,_,right,write⟩⟩
  · rintro ⟨_,_,_,_,_,lhs,get,⟨yes,rfl,rfl⟩|⟨no,_,rhs,write⟩⟩
    · exact .normal lhs (.normal get (.short yes))
    · refine .normal lhs (.normal get (.eval no (.normal rhs ?_)))
      rw [eq]
      exact .normal write rfl

def setResult (strict : Bool) (out : Outcome S Bool) : Outcome S Unit :=
  match out with
  | (.normal ok,t) => (if !ok && strict then .typeError else .normal (),t)
  | (.typeError,t) => (.typeError,t)
  | (.throwValue e,t) => (.throwValue e,t)

theorem failed_set_strict (t : Heap S) :
    setResult true (.normal false,t) = (.typeError,t) := rfl

theorem failed_set_sloppy (t : Heap S) :
    setResult false (.normal false,t) = (.normal (),t) := rfl

end JsProof.Objects.Compound

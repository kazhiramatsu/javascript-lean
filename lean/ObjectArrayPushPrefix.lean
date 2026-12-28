import ObjectArrayEdit

/-!
The strict write which stops push can fail after any number of
committed placements. Every earlier effect remains when it fails.
Length overflow is separated from a failure while editing.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayUpdate
open Values

variable {S : Type} {ops : ArrayEdit.Ops S} {i n work : Nat}
  {h t u : Heap S} {xs : List Value} {req : Request} {p : Plan}

theorem committed_prefix
    (exec : Executes ops h req (.typeError,t) work)
    (start : prepare ops h req = some (.normal p,u)) :
    ∃ before action after prior,
      p.script = before ++ action :: after ∧
      ArrayEdit.Steps ops u before ⟨.normal (),prior,before⟩ ∧
      ArrayEdit.Action.perform ops prior action = some (.typeError,t) := by
  generalize eq : (Objects.Completion.typeError (A:=Value),t) = out at exec
  cases exec with
  | typeError early => rw [start] at early;cases early
  | thrown => cases eq
  | @ready _ _ tr ready steps =>
    rw [start] at ready
    cases ready
    obtain ⟨result,heap,attempted⟩ := tr
    cases result with
    | typeError =>
      cases eq
      obtain ⟨before,a,after,prior,split,_,done,stop⟩ :=
        steps.committed (by intro bad;cases bad)
      exact ⟨before,a,after,prior,split,done,stop⟩
    | _ => cases eq

theorem push_prepared {size : ArraySearch.Offset}
    (measure : ArrayEdit.measure ops h i = some (.normal size,h))
    (length : ArraySearch.toLength size = n)
    (fits : n+xs.length ≤ ArraySearch.limit) :
    prepare ops h ⟨.ends .push,.object i,xs⟩ =
      some (.normal (.ends (ArrayEnds.insert i n n xs)),h) := by
  apply ends_setup.mpr
  have receiver : ArraySearch.toObject ops.base h (.object i) = some (.normal i,h) := rfl
  rw [ArrayEnds.captured receiver measure,length]
  exact ArrayEnds.permitted fits

theorem push_prefix {size : ArraySearch.Offset}
    (measure : ArrayEdit.measure ops h i = some (.normal size,h))
    (length : ArraySearch.toLength size = n)
    (fits : n+xs.length ≤ ArraySearch.limit)
    (exec : Executes ops h ⟨.ends .push,.object i,xs⟩ (.typeError,t) work) :
    ∃ before action after prior,
      ArrayEdit.placements i n xs ++ [.resize i (n+xs.length)] = before ++ action :: after ∧
      ArrayEdit.Steps ops h before ⟨.normal (),prior,before⟩ ∧
      ArrayEdit.Action.perform ops prior action = some (.typeError,t) := by
  have split := committed_prefix exec (push_prepared measure length fits)
  dsimp only [Plan.script] at split
  rwa [ArrayEnds.push] at split

end JsProof.Objects.ArrayUpdate

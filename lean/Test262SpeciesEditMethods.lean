import Test262SpeciesEditOps

/-! Match the standard method table and reuse the generic slice, splice
and concat trace relations. The species parameter can supply a custom
constructor, with the same ArraySpeciesCreate relation in all cases. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesEdits
open Objects

inductive Method where
  | cut (m : ArrayEdit.Method)
  | concat
  deriving Lean.ToExpr, Repr

def Method.name : Method → String
  | .cut m => EditScripts.name (.cut m)
  | .concat => "concat"

def Method.arity : Method → Nat
  | .cut m => EditScripts.arity (.cut m)
  | .concat => 1

def Installed (m : Method) : Prop :=
  Constructors.Binds (Properties.standard "Array") ["Array","prototype",m.name]
    ⟨["Array","prototype"],m.name,m.name,m.arity⟩

theorem installed (m : Method) : Installed m := by
  cases m with
  | cut method => exact EditScripts.intrinsic (.cut method)
  | concat => exact ConcatScripts.intrinsic

def invoke (ops : ArraySpecies.Ops State) (h : Realm) (id : ObjectId)
    (xs : List V) : Method → Option (Outcome State V)
  | .cut m => ArrayUpdate.invoke (edit ops) h ⟨.cut m,.object id,xs⟩ SpeciesScripts.budget
  | .concat => ArrayConcat.invoke (concat ops) h (.object id) xs SpeciesScripts.budget

def Executes (ops : ArraySpecies.Ops State) (h : Realm) (id : ObjectId)
    (xs : List V) (method : Method) (out : Outcome State V) : Prop :=
  ∃ work, (match method with
    | .cut m => ArrayUpdate.Executes (edit ops) h ⟨.cut m,.object id,xs⟩ out work
    | .concat => ArrayConcat.Executes (concat ops) h (.object id) xs out work) ∧
    work ≤ SpeciesScripts.budget

variable {ops : ArraySpecies.Ops State} {h t u : Realm} {id : ObjectId}
  {xs : List V} {method : Method} {out other : Outcome State V}

theorem invoke_iff : invoke ops h id xs method = some out ↔ Executes ops h id xs method out := by
  cases method with
  | cut => exact ArrayUpdate.invoke_iff
  | concat => exact ArrayConcat.invoke_iff

theorem Executes.unique (a : Executes ops h id xs method out)
    (b : Executes ops h id xs method other) : out = other :=
  Option.some.inj ((invoke_iff.mpr a).symm.trans (invoke_iff.mpr b))

theorem concat_begin {target : Nat} :
    ArrayConcat.beginCall (concat ops) h (.object id) = some (.normal (id,target),t) ↔
    ArraySpecies.Creates ops h id 0 (.normal target,t) := by
  rw [ArrayConcat.begin_iff]
  constructor
  · rintro ⟨boxed,eq,created⟩
    change some (Objects.Completion.normal id,h) = some (Objects.Completion.normal id,boxed) at eq
    cases eq
    exact creates.mp created
  · intro created
    exact ⟨h,rfl,creates.mpr created⟩

theorem concat_result {v : V} (ok : Executes ops h id xs .concat (.normal v,t)) :
    ∃ target start final work,
      ArraySpecies.Creates ops h id 0 (.normal target,start) ∧
      ArrayConcat.All (concat ops) target start 0 (.object id :: xs) final work ∧
      put final target Assign.lengthKey (SpeciesScripts.index work) = some (.normal (),t) ∧
      v = .object target ∧ work ≤ SpeciesScripts.budget := by
  obtain ⟨work,ran,small⟩ := ok
  obtain ⟨i,target,a,start,last,box,made,all,write,answer⟩ :=
    ArrayConcat.Executes.success ran
  cases box
  exact ⟨target,start,last,work,creates.mp made,all,write,answer,small⟩

theorem concat_abrupt {v : V}
    (raised : ArraySpecies.Creates ops h id 0 (.throwValue v,t)) (xs : List V) :
    invoke ops h id xs .concat = some (.throwValue v,t) :=
  ArrayConcat.species_throws (i := id) rfl (creates.mpr raised)

end JsProof.Test262.SpeciesEdits

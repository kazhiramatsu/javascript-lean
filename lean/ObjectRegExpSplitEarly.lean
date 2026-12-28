import ObjectRegExpSplit

/-! If an execution reaches a result while no constructor is available,
the same outcome follows for every real constructor implementation.
This applies to getter failures and early TypeErrors, including all
effects of earlier reads and conversions. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSplit

variable {S : Type}

open RegExpMatchAll (Matcher)

def early (op : Ops S) : Ops S := {op with realm.construct := fun _ _ _ _ => none}

theorem early_flags {op : Ops S} (before : Built (early op) i s lim c h out) :
    Built op i s lim c h out := by
  cases before with
  | typeError read => exact .typeError read
  | thrown read => exact .thrown read
  | normal read converted =>
    refine .normal read ?_
    cases converted with
    | typeError coerce => exact .typeError coerce
    | thrown coerce => exact .thrown coerce
    | normal _ constructed => cases constructed with
      | typeError eq | thrown eq | normal eq _ => cases eq

theorem early_subject {op : Ops S} (before : Entered (early op) h i arg lim out) :
    Entered op h i arg lim out := by
  cases before with
  | typeError coerce => exact .typeError coerce
  | thrown coerce => exact .thrown coerce
  | normal coerce chosen =>
    refine .normal coerce ?_
    cases chosen with
    | typeError selected => exact .typeError selected
    | thrown selected => exact .thrown selected
    | normal selected before => exact .normal selected (early_flags before)

theorem early_result {op : Ops S} (before : Applied (early op) h r arg lim out) :
    Applied op h r arg lim out := by
  cases r with
  | primitive | symbol => exact before
  | object => exact early_subject before

theorem independent {op : Ops S} (before : run (early op) h r arg lim = some out)
    (implementation : Heap S → ObjectId → ObjectId → Values.Text → Option (Outcome S Matcher)) :
    run {op with realm.construct := implementation} h r arg lim = some out :=
  run_iff.mpr (early_result (run_iff.mp before))

end JsProof.Objects.RegExpSplit

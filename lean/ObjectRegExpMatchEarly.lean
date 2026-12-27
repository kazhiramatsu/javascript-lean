import ObjectRegExpMatchAll

/-! If an execution reaches a result while no constructor is available,
the same outcome follows for every real constructor implementation.
This applies to getter failures and early TypeErrors, including all
effects of earlier reads and conversions. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpMatchAll

variable {S : Type}

def early (op : Ops S) : Ops S := {op with construct := fun _ _ _ _ => none}

theorem early_flags {op : Ops S} (before : Built (early op) i s c h out) :
    Built op i s c h out := by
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

theorem early_subject {op : Ops S} (before : Started (early op) h i arg out) :
    Started op h i arg out := by
  cases before with
  | typeError coerce => exact .typeError coerce
  | thrown coerce => exact .thrown coerce
  | normal coerce chosen =>
    refine .normal coerce ?_
    cases chosen with
    | typeError selected => exact .typeError selected
    | thrown selected => exact .thrown selected
    | normal selected before => exact .normal selected (early_flags before)

theorem early_result {op : Ops S} (before : Applied (early op) h r arg out) :
    Applied op h r arg out := by
  cases r with
  | primitive | symbol => exact before
  | object => exact early_subject before

theorem independent {op : Ops S} (before : run (early op) h r arg = some out)
    (implementation : Heap S → ObjectId → ObjectId → Values.Text → Option (Outcome S Matcher)) :
    run {op with construct := implementation} h r arg = some out :=
  run_iff.mpr (early_result (run_iff.mp before))

end JsProof.Objects.RegExpMatchAll

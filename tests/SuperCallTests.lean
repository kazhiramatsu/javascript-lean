import SuperCallClosed

/-! Event-order controls on the independent transition system. The extra
cases exercise hooks beyond the closed Test262 constructor grammar. -/
set_option backward.match.sparseCases false

namespace JsProof.SuperCall.Tests

inductive Failure where
  | lookup | args | invalid | parent | duplicate | fields
  deriving Repr, DecidableEq

inductive Event where
  | lookup | args | construct (fn arg target : Nat) | bind (v : Nat) | fields (v : Nat)
  deriving Repr, DecidableEq

private def hooks (fail : Option Failure) : Ops (List Event) Failure Nat Nat Nat where
  lookup s := (if fail = some .lookup then .error .lookup else .ok 7,s ++ [.lookup])
  arguments s := (if fail = some .args then .error .args else .ok 8,s ++ [.args])
  constructor _ := decide (fail ≠ some .invalid ∧ fail ≠ some .args)
  typeError := .invalid
  construct s fn arg target := (if fail = some .parent then .error .parent else .ok 10,
    s ++ [.construct fn arg target])
  bindThis s self := (if fail = some .duplicate then .error .duplicate else .ok (),s ++ [.bind self])
  elements s self := (if fail = some .fields then .error .fields else .ok (),s ++ [.fields self])

theorem no_arguments : run (hooks (some .lookup)) 9 [] =
    (.stopped .lookup .lookup,[.lookup]) := rfl

theorem argument_precedes_invalid : run (hooks (some .args)) 9 [] =
    (.stopped .arguments .args,[.lookup,.args]) := rfl

theorem invalid_after_argument : run (hooks (some .invalid)) 9 [] =
    (.stopped .invalid .invalid,[.lookup,.args]) := rfl

theorem parent_unbound : run (hooks (some .parent)) 9 [] =
    (.stopped .construct .parent,[.lookup,.args,.construct 7 8 9]) := rfl

theorem duplicate_after_parent : run (hooks (some .duplicate)) 9 [] =
    (.stopped .bindThis .duplicate,[.lookup,.args,.construct 7 8 9,.bind 10]) := rfl

theorem fields_after_binding : run (hooks (some .fields)) 9 [] =
    (.initializer 10 .fields,[.lookup,.args,.construct 7 8 9,.bind 10,.fields 10]) := rfl

theorem finished : run (hooks none) 9 [] =
    (.normal 10,[.lookup,.args,.construct 7 8 9,.bind 10,.fields 10]) := rfl

end JsProof.SuperCall.Tests

#print axioms JsProof.SuperCall.Tests.no_arguments
#print axioms JsProof.SuperCall.Tests.argument_precedes_invalid
#print axioms JsProof.SuperCall.Tests.invalid_after_argument
#print axioms JsProof.SuperCall.Tests.parent_unbound
#print axioms JsProof.SuperCall.Tests.duplicate_after_parent
#print axioms JsProof.SuperCall.Tests.fields_after_binding
#print axioms JsProof.SuperCall.Tests.finished

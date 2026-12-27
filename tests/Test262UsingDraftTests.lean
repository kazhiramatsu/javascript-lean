import Test262UsingDraft
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.Completions.UsingDraft.Tests


def acceptable {α} (d : Driver α) (strict : Bool) (src : String) : Bool :=
  match lexAll src with
  | .ok ts => match parse ts with
    | some tests => check d strict tests
    | none => false
  | .error _ => false

def compare (body expected : String) :=
  "assert.sameValue(eval('" ++ body ++ "'), " ++ expected ++ ");"


theorem mixed : acceptable driver true
    (compare "23;{using test262id1=undefined,test262id2=null;}" "23") = true := by kernel_rfl

theorem duplicate : acceptable driver false
    (compare "{using test262id1=null,test262id1=null;}" "undefined") = false := by kernel_rfl

theorem empty_stack (c : Completion) :
    dispose c ([] : List Nat) = some c := rfl

theorem sync_only : acceptable driver false
    (compare "{await using test262id1=null;}" "undefined") = false := by kernel_rfl

theorem missing_initializer : acceptable driver true
    (compare "{using test262id1;}" "undefined") = false := by kernel_rfl

theorem other_primitive : acceptable driver false
    (compare "7;{using test262id1=0;}" "7") = false := by kernel_rfl

theorem needs_block : acceptable driver true
    (compare "using test262id1=null;" "undefined") = false := by kernel_rfl

theorem needs_binding : acceptable driver false
    (compare "{using;}" "undefined") = false := by kernel_rfl

theorem no_separator : acceptable driver false
    (compare "{using test262id1=null test262id2=null;}" "undefined") = false := by kernel_rfl

theorem no_asi :
    read false [⟨.lc,false⟩,⟨.word "using",false⟩,⟨.word "test262id9",true⟩,⟨.eq,false⟩,
      ⟨.word "null",false⟩,⟨.semi,false⟩,⟨.rc,false⟩] = none := by kernel_rfl

theorem expects_prior : acceptable driver true
    (compare "37;{using test262id1=null;}" "undefined") = false := by kernel_rfl

theorem reads_complete : acceptable driver true
    (compare "{using test262id1=null;}0" "undefined") = false := by kernel_rfl

theorem no_shadow : acceptable driver false
    (compare "{using undefined=null;}" "undefined") = false := by kernel_rfl

theorem edition_isolation : acceptable flat true
    (compare "{using test262id1=null;}" "undefined") = false := by kernel_rfl

end JsProof.Test262.Completions.UsingDraft.Tests

#print axioms JsProof.Test262.Completions.UsingDraft.Program
#print axioms JsProof.Test262.Completions.UsingDraft.Program.items
#print axioms JsProof.Test262.Completions.UsingDraft.register
#print axioms JsProof.Test262.Completions.UsingDraft.prepare
#print axioms JsProof.Test262.Completions.UsingDraft.dispose
#print axioms JsProof.Test262.Completions.UsingDraft.Program.eval
#print axioms JsProof.Test262.Completions.UsingDraft.admitted
#print axioms JsProof.Test262.Completions.UsingDraft.register_iff
#print axioms JsProof.Test262.Completions.UsingDraft.unchanged
#print axioms JsProof.Test262.Completions.UsingDraft.initialized
#print axioms JsProof.Test262.Completions.UsingDraft.completion
#print axioms JsProof.Test262.Completions.UsingDraft.eval_of_initialization
#print axioms JsProof.Test262.Completions.UsingDraft.rest
#print axioms JsProof.Test262.Completions.UsingDraft.block
#print axioms JsProof.Test262.Completions.UsingDraft.read
#print axioms JsProof.Test262.Completions.UsingDraft.driver
#print axioms JsProof.Test262.Completions.UsingDraft.separate
#print axioms JsProof.Test262.Completions.UsingDraft.step
#print axioms JsProof.Test262.Completions.UsingDraft.frame
#print axioms JsProof.Test262.Completions.UsingDraft.Tests.mixed
#print axioms JsProof.Test262.Completions.UsingDraft.Tests.duplicate
#print axioms JsProof.Test262.Completions.UsingDraft.Tests.empty_stack
#print axioms JsProof.Test262.Completions.UsingDraft.Tests.sync_only
#print axioms JsProof.Test262.Completions.UsingDraft.Tests.missing_initializer
#print axioms JsProof.Test262.Completions.UsingDraft.Tests.other_primitive
#print axioms JsProof.Test262.Completions.UsingDraft.Tests.needs_block
#print axioms JsProof.Test262.Completions.UsingDraft.Tests.needs_binding
#print axioms JsProof.Test262.Completions.UsingDraft.Tests.no_separator
#print axioms JsProof.Test262.Completions.UsingDraft.Tests.no_asi
#print axioms JsProof.Test262.Completions.UsingDraft.Tests.expects_prior
#print axioms JsProof.Test262.Completions.UsingDraft.Tests.reads_complete
#print axioms JsProof.Test262.Completions.UsingDraft.Tests.no_shadow
#print axioms JsProof.Test262.Completions.UsingDraft.Tests.edition_isolation

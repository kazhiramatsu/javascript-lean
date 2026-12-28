import Test262ReferenceAliases
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ReferenceAliases.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def string (x op : String) :=
  "var item=new String('test');var itemRef=item;item+='" ++ x ++
  "';if(item" ++ op ++ "itemRef){throw new Test262Error('err');};"

def triple := "var items=new Array('a','b','c');var itemsRef=items;"

def mutation (next : String) (expect : String) :=
  triple ++ "items.push('z');var itemsRef=items;if(itemsRef.length!==4){throw new Test262Error('e');};" ++
  triple ++ "items[1]='" ++ next ++ "';if(itemsRef[1]!=='" ++ expect ++
  "'){throw new Test262Error('bad'+(itemsRef[1]));};"

theorem mutation_passes : test (mutation "beta" "beta") = true := by kernel_rfl
theorem boxed_append : test (string "x" "==") = true := by kernel_rfl
theorem empty_suffix : test (string "" "==") = false := by kernel_rfl

theorem extra : test (string "x" "===") = false := by kernel_rfl
theorem gap : test (string "x" "= =") = false := by kernel_rfl
theorem old_value : test (mutation "beta" "b") = false := by kernel_rfl
theorem tail : test (mutation "beta" "beta" ++ "items=[];") = false := by kernel_rfl

def replacement (space : String) :=
  triple ++ "items=new Array('a','b');if(items==itemsRef){throw" ++ space ++ "new Test262Error('fail');};"

theorem new_identity : test (replacement " ") = true := by kernel_rfl
theorem abrupt_newline : test (replacement "\n") = false := by kernel_rfl


end JsProof.Test262.ReferenceAliases.Tests

#print axioms JsProof.Test262.ReferenceAliases.arrayProto
#print axioms JsProof.Test262.ReferenceAliases.methodId
#print axioms JsProof.Test262.ReferenceAliases.realm
#print axioms JsProof.Test262.ReferenceAliases.normal
#print axioms JsProof.Test262.ReferenceAliases.exactLength
#print axioms JsProof.Test262.ReferenceAliases.exact_length
#print axioms JsProof.Test262.ReferenceAliases.descriptorLength
#print axioms JsProof.Test262.ReferenceAliases.descriptor_length
#print axioms JsProof.Test262.ReferenceAliases.convert
#print axioms JsProof.Test262.ReferenceAliases.search
#print axioms JsProof.Test262.ReferenceAliases.store
#print axioms JsProof.Test262.ReferenceAliases.ops
#print axioms JsProof.Test262.ReferenceAliases.allocate
#print axioms JsProof.Test262.ReferenceAliases.assignArray
#print axioms JsProof.Test262.ReferenceAliases.Assigned
#print axioms JsProof.Test262.ReferenceAliases.assigned_iff
#print axioms JsProof.Test262.ReferenceAliases.fresh
#print axioms JsProof.Test262.ReferenceAliases.alias
#print axioms JsProof.Test262.ReferenceAliases.request
#print axioms JsProof.Test262.ReferenceAliases.push
#print axioms JsProof.Test262.ReferenceAliases.pushed
#print axioms JsProof.Test262.ReferenceAliases.text
#print axioms JsProof.Test262.ReferenceAliases.Triple
#print axioms JsProof.Test262.ReferenceAliases.Triple.values
#print axioms JsProof.Test262.ReferenceAliases.array
#print axioms JsProof.Test262.ReferenceAliases.pair
#print axioms JsProof.Test262.ReferenceAliases.prepare
#print axioms JsProof.Test262.ReferenceAliases.firstId
#print axioms JsProof.Test262.ReferenceAliases.secondId
#print axioms JsProof.Test262.ReferenceAliases.field
#print axioms JsProof.Test262.ReferenceAliases.first
#print axioms JsProof.Test262.ReferenceAliases.grown
#print axioms JsProof.Test262.ReferenceAliases.kept
#print axioms JsProof.Test262.ReferenceAliases.second
#print axioms JsProof.Test262.ReferenceAliases.revised
#print axioms JsProof.Test262.ReferenceAliases.modify
#print axioms JsProof.Test262.ReferenceAliases.replaced
#print axioms JsProof.Test262.ReferenceAliases.prepared
#print axioms JsProof.Test262.ReferenceAliases.plan
#print axioms JsProof.Test262.ReferenceAliases.push_plan
#print axioms JsProof.Test262.ReferenceAliases.push_actions
#print axioms JsProof.Test262.ReferenceAliases.two_writes
#print axioms JsProof.Test262.ReferenceAliases.perform
#print axioms JsProof.Test262.ReferenceAliases.appended
#print axioms JsProof.Test262.ReferenceAliases.updated
#print axioms JsProof.Test262.ReferenceAliases.reassigned
#print axioms JsProof.Test262.ReferenceAliases.StringCase.before
#print axioms JsProof.Test262.ReferenceAliases.StringCase.base
#print axioms JsProof.Test262.ReferenceAliases.StringCase.id
#print axioms JsProof.Test262.ReferenceAliases.StringCase.wrapper
#print axioms JsProof.Test262.ReferenceAliases.StringCase.allocated
#print axioms JsProof.Test262.ReferenceAliases.StringCase.shared
#print axioms JsProof.Test262.ReferenceAliases.StringCase.after
#print axioms JsProof.Test262.ReferenceAliases.StringCase.prepare
#print axioms JsProof.Test262.ReferenceAliases.StringCase.assign
#print axioms JsProof.Test262.ReferenceAliases.StringCase.equal
#print axioms JsProof.Test262.ReferenceAliases.StringCase.created
#print axioms JsProof.Test262.ReferenceAliases.StringCase.appended
#print axioms JsProof.Test262.ReferenceAliases.StringCase.compared
#print axioms JsProof.Test262.ReferenceAliases.StringCase.different
#print axioms JsProof.Test262.ReferenceAliases.StringCase.empty
#print axioms JsProof.Test262.ReferenceAliases.Tokens
#print axioms JsProof.Test262.ReferenceAliases.readPart
#print axioms JsProof.Test262.ReferenceAliases.lex
#print axioms JsProof.Test262.ReferenceAliases.scanned
#print axioms JsProof.Test262.ReferenceAliases.Program
#print axioms JsProof.Test262.ReferenceAliases.Read.literal
#print axioms JsProof.Test262.ReferenceAliases.Read.diagnostic
#print axioms JsProof.Test262.ReferenceAliases.Read.comparison
#print axioms JsProof.Test262.ReferenceAliases.Read.alias
#print axioms JsProof.Test262.ReferenceAliases.Read.array
#print axioms JsProof.Test262.ReferenceAliases.Read.pair
#print axioms JsProof.Test262.ReferenceAliases.Read.mutate
#print axioms JsProof.Test262.ReferenceAliases.Read.replace
#print axioms JsProof.Test262.ReferenceAliases.Read.arrays
#print axioms JsProof.Test262.ReferenceAliases.Read.stringCase
#print axioms JsProof.Test262.ReferenceAliases.Read.script
#print axioms JsProof.Test262.ReferenceAliases.parse
#print axioms JsProof.Test262.ReferenceAliases.parse_iff
#print axioms JsProof.Test262.ReferenceAliases.comparison
#print axioms JsProof.Test262.ReferenceAliases.sameArray
#print axioms JsProof.Test262.ReferenceAliases.Runs
#print axioms JsProof.Test262.ReferenceAliases.check
#print axioms JsProof.Test262.ReferenceAliases.same
#print axioms JsProof.Test262.ReferenceAliases.check_iff
#print axioms JsProof.Test262.ReferenceAliases.Pass
#print axioms JsProof.Test262.ReferenceAliases.pass_both
#print axioms JsProof.Test262.ReferenceAliases.replay
#print axioms JsProof.Test262.ReferenceAliases.Tests.mutation_passes
#print axioms JsProof.Test262.ReferenceAliases.Tests.boxed_append
#print axioms JsProof.Test262.ReferenceAliases.Tests.empty_suffix
#print axioms JsProof.Test262.ReferenceAliases.Tests.extra
#print axioms JsProof.Test262.ReferenceAliases.Tests.gap
#print axioms JsProof.Test262.ReferenceAliases.Tests.old_value
#print axioms JsProof.Test262.ReferenceAliases.Tests.tail
#print axioms JsProof.Test262.ReferenceAliases.Tests.new_identity
#print axioms JsProof.Test262.ReferenceAliases.Tests.abrupt_newline

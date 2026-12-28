import Test262BlockKeys
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.BlockKeys.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false

def mixedSource (p q after : String) :=
  "function fn(x){let a=[];for(" ++ p ++ " p in x){a.push(function(){return" ++ q
  ++ "p;});}let k=0;for(let q in x){assert.sameValue(q,a[k]());" ++ after
  ++ ";}}fn({a:[7],b:2,c:{v:19},get d(){},set e(x){}});"

theorem live_closures : accepts (mixedSource "let" " " "++k") = true := by kernel_rfl

def sample : Round := ⟨.dense [21,29],[
  ⟨.length,.number 2,[]⟩,⟨.index 0,.string [48],[]⟩,⟨.index 1,.string [49],[]⟩,
  ⟨.index 2,.undefined,[]⟩]⟩

theorem missing : check (.props [sample]) = true := by kernel_rfl

theorem shared_binding : accepts (mixedSource "var" " " "++k") = false := by kernel_rfl
theorem newline_return : accepts (mixedSource "let" "\n" "++k") = false := by kernel_rfl
theorem unchanged_counter : accepts (mixedSource "let" " " "k") = false := by kernel_rfl
theorem no_leftovers : accepts (mixedSource "let" " " "++k" ++ "fn();") = false := by kernel_rfl

def props :=
  "function props(x){var array=[];for(let p in x)array.push(p);return array;}var subject;"

def trial (record ans : String) :=
  "subject=props(" ++ record ++ ");assert.sameValue(subject.length,1,'n');"
  ++ "assert.sameValue(subject[0]," ++ ans ++ ",'first');"
  ++ "assert.sameValue(subject[1],undefined,'next');"
  ++ "assert.sameValue(subject[2],undefined,'third');"
  ++ "assert.sameValue(subject[3],undefined,'last');"

def twice := trial "{x:8}" "'x'" ++ trial "[71]" "'0'"

theorem successive_calls : accepts (props ++ twice ++ twice) = true := by kernel_rfl

theorem bad_key :
    accepts (props ++ twice ++ trial "{x:13}" "'y'" ++ trial "[3]" "'0'") = false := by kernel_rfl

theorem duplicate_key :
    accepts (props ++ twice ++ trial "{x:3,x:4}" "'x'" ++ trial "[3]" "'0'") = false := by kernel_rfl

theorem incomplete : accepts (props ++ twice) = false := by kernel_rfl
theorem uncalled : check (.props []) = false := by kernel_rfl


end JsProof.Test262.BlockKeys.Tests

#print axioms JsProof.Test262.BlockKeys.Input
#print axioms JsProof.Test262.BlockKeys.text
#print axioms JsProof.Test262.BlockKeys.cell
#print axioms JsProof.Test262.BlockKeys.ordinary
#print axioms JsProof.Test262.BlockKeys.dense
#print axioms JsProof.Test262.BlockKeys.arrayProto
#print axioms JsProof.Test262.BlockKeys.Input.heap
#print axioms JsProof.Test262.BlockKeys.names
#print axioms JsProof.Test262.BlockKeys.Enumerated
#print axioms JsProof.Test262.BlockKeys.names_iff
#print axioms JsProof.Test262.BlockKeys.Enumerated.exact
#print axioms JsProof.Test262.BlockKeys.Enumerated.again
#print axioms JsProof.Test262.BlockKeys.accessors
#print axioms JsProof.Test262.BlockKeys.empty
#print axioms JsProof.Test262.BlockKeys.allocated
#print axioms JsProof.Test262.BlockKeys.read
#print axioms JsProof.Test262.BlockKeys.read_access
#print axioms JsProof.Test262.BlockKeys.method
#print axioms JsProof.Test262.BlockKeys.request
#print axioms JsProof.Test262.BlockKeys.push
#print axioms JsProof.Test262.BlockKeys.Pushed
#print axioms JsProof.Test262.BlockKeys.push_iff
#print axioms JsProof.Test262.BlockKeys.Pushed.lookup
#print axioms JsProof.Test262.BlockKeys.initial
#print axioms JsProof.Test262.BlockKeys.lookup
#print axioms JsProof.Test262.BlockKeys.lookup_eq
#print axioms JsProof.Test262.BlockKeys.gather
#print axioms JsProof.Test262.BlockKeys.Appended
#print axioms JsProof.Test262.BlockKeys.gather_iff
#print axioms JsProof.Test262.BlockKeys.observe
#print axioms JsProof.Test262.BlockKeys.Stored
#print axioms JsProof.Test262.BlockKeys.stored_iff
#print axioms JsProof.Test262.BlockKeys.returned
#print axioms JsProof.Test262.BlockKeys.Returned
#print axioms JsProof.Test262.BlockKeys.returned_iff
#print axioms JsProof.Test262.BlockKeys.Returned.exact
#print axioms JsProof.Test262.BlockKeys.Entry
#print axioms JsProof.Test262.BlockKeys.Batch
#print axioms JsProof.Test262.BlockKeys.capturePush
#print axioms JsProof.Test262.BlockKeys.Captured
#print axioms JsProof.Test262.BlockKeys.capturePush_iff
#print axioms JsProof.Test262.BlockKeys.Captured.fresh
#print axioms JsProof.Test262.BlockKeys.capture
#print axioms JsProof.Test262.BlockKeys.Saved
#print axioms JsProof.Test262.BlockKeys.capture_iff
#print axioms JsProof.Test262.BlockKeys.Saved.projection
#print axioms JsProof.Test262.BlockKeys.Saved.recovered
#print axioms JsProof.Test262.BlockKeys.invoke
#print axioms JsProof.Test262.BlockKeys.Compared
#print axioms JsProof.Test262.BlockKeys.invoke_iff
#print axioms JsProof.Test262.BlockKeys.Compared.count
#print axioms JsProof.Test262.BlockKeys.closureRun
#print axioms JsProof.Test262.BlockKeys.target
#print axioms JsProof.Test262.BlockKeys.Repeated
#print axioms JsProof.Test262.BlockKeys.closure_iff
#print axioms JsProof.Test262.BlockKeys.Repeated.correspondence
#print axioms JsProof.Test262.BlockKeys.Query
#print axioms JsProof.Test262.BlockKeys.Query.key
#print axioms JsProof.Test262.BlockKeys.Literal
#print axioms JsProof.Test262.BlockKeys.Literal.value
#print axioms JsProof.Test262.BlockKeys.Claim
#print axioms JsProof.Test262.BlockKeys.Round
#print axioms JsProof.Test262.BlockKeys.Program
#print axioms JsProof.Test262.BlockKeys.verify
#print axioms JsProof.Test262.BlockKeys.Observed
#print axioms JsProof.Test262.BlockKeys.verify_iff
#print axioms JsProof.Test262.BlockKeys.Observed.reads
#print axioms JsProof.Test262.BlockKeys.run
#print axioms JsProof.Test262.BlockKeys.Series
#print axioms JsProof.Test262.BlockKeys.run_iff
#print axioms JsProof.Test262.BlockKeys.last_round
#print axioms JsProof.Test262.BlockKeys.lex
#print axioms JsProof.Test262.BlockKeys.Read.literal
#print axioms JsProof.Test262.BlockKeys.Read.query
#print axioms JsProof.Test262.BlockKeys.Read.claims
#print axioms JsProof.Test262.BlockKeys.Read.queries
#print axioms JsProof.Test262.BlockKeys.Read.values
#print axioms JsProof.Test262.BlockKeys.Read.fields
#print axioms JsProof.Test262.BlockKeys.Read.input
#print axioms JsProof.Test262.BlockKeys.Read.rounds
#print axioms JsProof.Test262.BlockKeys.Read.loop
#print axioms JsProof.Test262.BlockKeys.Read.props
#print axioms JsProof.Test262.BlockKeys.Read.mixed
#print axioms JsProof.Test262.BlockKeys.Read.captures
#print axioms JsProof.Test262.BlockKeys.Read.script
#print axioms JsProof.Test262.BlockKeys.parse
#print axioms JsProof.Test262.BlockKeys.parse_iff
#print axioms JsProof.Test262.BlockKeys.finish
#print axioms JsProof.Test262.BlockKeys.finished
#print axioms JsProof.Test262.BlockKeys.check
#print axioms JsProof.Test262.BlockKeys.Performed
#print axioms JsProof.Test262.BlockKeys.Effects
#print axioms JsProof.Test262.BlockKeys.check_iff
#print axioms JsProof.Test262.BlockKeys.mixedKeys
#print axioms JsProof.Test262.BlockKeys.Effects.five
#print axioms JsProof.Test262.BlockKeys.Pass
#print axioms JsProof.Test262.BlockKeys.pass_both
#print axioms JsProof.Test262.BlockKeys.replay
#print axioms JsProof.Test262.BlockKeys.Pass.effects
#print axioms JsProof.Test262.BlockKeys.Tests.live_closures
#print axioms JsProof.Test262.BlockKeys.Tests.missing
#print axioms JsProof.Test262.BlockKeys.Tests.shared_binding
#print axioms JsProof.Test262.BlockKeys.Tests.newline_return
#print axioms JsProof.Test262.BlockKeys.Tests.unchanged_counter
#print axioms JsProof.Test262.BlockKeys.Tests.no_leftovers
#print axioms JsProof.Test262.BlockKeys.Tests.successive_calls
#print axioms JsProof.Test262.BlockKeys.Tests.bad_key
#print axioms JsProof.Test262.BlockKeys.Tests.duplicate_key
#print axioms JsProof.Test262.BlockKeys.Tests.incomplete
#print axioms JsProof.Test262.BlockKeys.Tests.uncalled

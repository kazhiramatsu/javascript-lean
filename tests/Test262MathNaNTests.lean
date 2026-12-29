import Test262MathNaN
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.MathNaN.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : (log .angle usual).length = 14 := by kernel_rfl
example : (log (.extreme true) usual).length = 162 := by kernel_rfl
example : labels .bca = (0,1) := by kernel_rfl
example : (array (Phase.bac.row (.negZero,.posZero))).own (Objects.Assign.indexKey 1) =
    some (.fresh (.primitive (.number .nan))) := by kernel_rfl
example : ((lex "i\n++){").toOption.bind (Read.advance "i")) = none := by kernel_rfl
example : ((lex "vals[3] = +0 vals[4];").toOption.bind (Read.write "vals" 3)) = none := by kernel_rfl
example : ((lex "vals[3] = +0/*\n*/vals[4];").toOption.bind (Read.write "vals" 3)).isSome = true := by kernel_rfl
example : ((lex "if(i===2){k=1;}").toOption.bind (Read.branch 2 "l" 1)) = none := by kernel_rfl
example : ((lex "args[l]=vals[j];").toOption.bind (Read.setOther "l" "jj")) = none := by kernel_rfl
example : ((lex "for(var i=0;i<2;i++){args[i]=NaN;").toOption.bind (Read.outer true 2)) = none := by kernel_rfl
example : ((lex "for(var j=0;j<=valnum;j++){").toOption.bind (Read.inner "j")) = none := by kernel_rfl
example : ((lex "vals[0]=1e999x;").toOption.bind (Read.write "vals" 0)) = none := by kernel_rfl

example : inspect "var vals=new Array();vals[0]=0;vals[1]=-2;vals[2]=3;vals[3]=-0\nvals[4]=0.1;vals[5]=NaN;vals[6]=+Infinity;var valnum=7;var args=new Array();for(var i=0;i<2;i++){args[i]=NaN;for(var j=0;j<valnum;j++){args[1 - i]=vals[j];assert.sameValue(Math.atan2(args[0],args[1]),NaN,\"(\"+args[0]+\", \"+args[1]+\")\");}}" = some true := by kernel_rfl
example : inspect "assert.sameValue(Math.min(NaN),NaN,\"NaN\");var vals=new Array();vals[0]=0;vals[1]=-2;vals[2]=3;vals[3]=-0\nvals[4]=0.1;vals[5]=NaN;vals[6]=+Infinity;var valnum=7;var args=new Array();for(var i=0;i<=1;i++){args[i]=NaN;for(var j=0;j<valnum;j++){args[1 - i]=vals[j];assert.sameValue(Math.min(args[0],args[1]),NaN,\"min(\"+args[0]+\", \"+args[1]+\")\");}}var k=1;var l=2;for(var i=0;i<=2;i++){args[i]=NaN;if(i===1){k=0;}else if(i===2){l=1;}for(var j=0;j<valnum;j++){for(var jj=0;jj<valnum;jj++){args[k]=vals[j];args[l]=vals[jj];assert.sameValue(Math.min(args[0],args[1],args[2]),NaN,\"min(\"+args[0]+\", \"+args[1]+\", \"+args[2]+\")\");}}}" = some true := by kernel_rfl

end JsProof.Test262.MathNaN.Tests

#print axioms JsProof.Test262.MathNaN.Row
#print axioms JsProof.Test262.MathNaN.Vector
#print axioms JsProof.Test262.MathNaN.Phase
#print axioms JsProof.Test262.MathNaN.Phase.pivot
#print axioms JsProof.Test262.MathNaN.Phase.row
#print axioms JsProof.Test262.MathNaN.Phase.pair
#print axioms JsProof.Test262.MathNaN.positions
#print axioms JsProof.Test262.MathNaN.labels
#print axioms JsProof.Test262.MathNaN.carries
#print axioms JsProof.Test262.MathNaN.pivot_unchanged
#print axioms JsProof.Test262.MathNaN.array
#print axioms JsProof.Test262.MathNaN.empty
#print axioms JsProof.Test262.MathNaN.Put
#print axioms JsProof.Test262.MathNaN.Own
#print axioms JsProof.Test262.MathNaN.Reads
#print axioms JsProof.Test262.MathNaN.Updated
#print axioms JsProof.Test262.MathNaN.Ready
#print axioms JsProof.Test262.MathNaN.step
#print axioms JsProof.Test262.MathNaN.row_read
#print axioms JsProof.Test262.MathNaN.row_has
#print axioms JsProof.Test262.MathNaN.Operation
#print axioms JsProof.Test262.MathNaN.Operation.name
#print axioms JsProof.Test262.MathNaN.Success
#print axioms JsProof.Test262.MathNaN.Applies
#print axioms JsProof.Test262.MathNaN.pair_ok
#print axioms JsProof.Test262.MathNaN.pairs
#print axioms JsProof.Test262.MathNaN.product
#print axioms JsProof.Test262.MathNaN.count
#print axioms JsProof.Test262.MathNaN.lastRow
#print axioms JsProof.Test262.MathNaN.Rows
#print axioms JsProof.Test262.MathNaN.Rows.length
#print axioms JsProof.Test262.MathNaN.Rows.results
#print axioms JsProof.Test262.MathNaN.rows
#print axioms JsProof.Test262.MathNaN.pairLog
#print axioms JsProof.Test262.MathNaN.tripleLog
#print axioms JsProof.Test262.MathNaN.log
#print axioms JsProof.Test262.MathNaN.pair_count
#print axioms JsProof.Test262.MathNaN.triple_count
#print axioms JsProof.Test262.MathNaN.log_count
#print axioms JsProof.Test262.MathNaN.last
#print axioms JsProof.Test262.MathNaN.tailRows
#print axioms JsProof.Test262.MathNaN.lastPair
#print axioms JsProof.Test262.MathNaN.Doubles
#print axioms JsProof.Test262.MathNaN.middle
#print axioms JsProof.Test262.MathNaN.finishSeed
#print axioms JsProof.Test262.MathNaN.Triples
#print axioms JsProof.Test262.MathNaN.Batch
#print axioms JsProof.Test262.MathNaN.doubles
#print axioms JsProof.Test262.MathNaN.triples
#print axioms JsProof.Test262.MathNaN.batch
#print axioms JsProof.Test262.MathNaN.Doubles.success
#print axioms JsProof.Test262.MathNaN.Triples.success
#print axioms JsProof.Test262.MathNaN.Batch.success
#print axioms JsProof.Test262.MathNaN.Mark
#print axioms JsProof.Test262.MathNaN.Token
#print axioms JsProof.Test262.MathNaN.Tokens
#print axioms JsProof.Test262.MathNaN.Read.Reader
#print axioms JsProof.Test262.MathNaN.Read.Words
#print axioms JsProof.Test262.MathNaN.Read.numeric
#print axioms JsProof.Test262.MathNaN.Read.item
#print axioms JsProof.Test262.MathNaN.Read.scan
#print axioms JsProof.Test262.MathNaN.Read.take
#print axioms JsProof.Test262.MathNaN.Read.sign
#print axioms JsProof.Test262.MathNaN.Read.scalar
#print axioms JsProof.Test262.MathNaN.Read.assertion
#print axioms JsProof.Test262.MathNaN.Read.advance
#print axioms JsProof.Test262.MathNaN.Read.arrayDecl
#print axioms JsProof.Test262.MathNaN.Read.write
#print axioms JsProof.Test262.MathNaN.lex
#print axioms JsProof.Test262.MathNaN.Table
#print axioms JsProof.Test262.MathNaN.Table.tail
#print axioms JsProof.Test262.MathNaN.Table.vector
#print axioms JsProof.Test262.MathNaN.Populated
#print axioms JsProof.Test262.MathNaN.populated
#print axioms JsProof.Test262.MathNaN.short
#print axioms JsProof.Test262.MathNaN.Printable
#print axioms JsProof.Test262.MathNaN.short_iff
#print axioms JsProof.Test262.MathNaN.ready
#print axioms JsProof.Test262.MathNaN.PrintableList
#print axioms JsProof.Test262.MathNaN.ready_iff
#print axioms JsProof.Test262.MathNaN.usual
#print axioms JsProof.Test262.MathNaN.usual_ready
#print axioms JsProof.Test262.MathNaN.nan_ready
#print axioms JsProof.Test262.MathNaN.printable
#print axioms JsProof.Test262.MathNaN.printable_iff
#print axioms JsProof.Test262.MathNaN.pair_print
#print axioms JsProof.Test262.MathNaN.from_row
#print axioms JsProof.Test262.MathNaN.note
#print axioms JsProof.Test262.MathNaN.ascii
#print axioms JsProof.Test262.MathNaN.Program
#print axioms JsProof.Test262.MathNaN.Read.single
#print axioms JsProof.Test262.MathNaN.Read.kind
#print axioms JsProof.Test262.MathNaN.Read.table
#print axioms JsProof.Test262.MathNaN.Read.reference
#print axioms JsProof.Test262.MathNaN.Read.arg
#print axioms JsProof.Test262.MathNaN.Read.inner
#print axioms JsProof.Test262.MathNaN.Read.outer
#print axioms JsProof.Test262.MathNaN.Read.test
#print axioms JsProof.Test262.MathNaN.Read.pairLoop
#print axioms JsProof.Test262.MathNaN.Read.setOther
#print axioms JsProof.Test262.MathNaN.Read.branch
#print axioms JsProof.Test262.MathNaN.Read.tripleLoop
#print axioms JsProof.Test262.MathNaN.parse
#print axioms JsProof.Test262.MathNaN.approved
#print axioms JsProof.Test262.MathNaN.Runs
#print axioms JsProof.Test262.MathNaN.approved_iff
#print axioms JsProof.Test262.MathNaN.Pass
#print axioms JsProof.Test262.MathNaN.verified
#print axioms JsProof.Test262.MathNaN.Pass.replay
#print axioms JsProof.Test262.MathNaN.Program.assertions
#print axioms JsProof.Test262.MathNaN.Runs.report
#print axioms JsProof.Test262.MathNaN.Pass.calls

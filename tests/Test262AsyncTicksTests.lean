import Test262Reflexivity
import Test262AsyncTicks
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncTicks.Tests


private def read (source : String) : Option Program := do
  let .ok tokens := lexAll source | none
  parse tokens

private def inspect (source : String) : Option Bool := (read source).map Program.check

private def direct_source := "var expected=[\"a\",\"1\",\"b\",\"2\",\"c\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){return iterable[Symbol.iterator]();}};} async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f();"
theorem direct_case : inspect direct_source = some true := by kernel_rfl

private def wrapped_source := "var expected=[\"a\",\"g\",\"1\",\"b\",\"g\",\"2\",\"c\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){var iter=iterable[Symbol.iterator](); return {next(){return Promise.resolve(iter.next());}};}};} async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f();"
theorem wrapped_case : inspect wrapped_source = some true := by kernel_rfl

private def adapter_source := "var expected=[\"a\",\"g\",\"g\",\"1\",\"2\",\"b\",\"g\",\"3\",\"4\",\"c\"]; var actual=[]; async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of [p]){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>actual.push(\"3\")).then(()=>actual.push(\"4\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f();"
theorem adapter_case : inspect adapter_source = some true := by kernel_rfl

private def caught_source := "var expected=[\"a\",\"1\",\"2\",\"d\"]; var actual=[]; async function f(){var p = Promise.resolve(0); Object.defineProperty(p,'constructor',{get(){throw new Error();}}); actual.push(\"a\"); for await(var x of [p]){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); f().catch(()=>actual.push(\"d\"));"
theorem caught_case : inspect caught_source = some true := by kernel_rfl

private def repeated_source := "var expected=[\"a\",\"a\",\"a\",\"a\",\"a\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){return iterable[Symbol.iterator]();}};} async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"a\");} actual.push(\"a\");} Promise.resolve(0).then(()=>actual.push(\"a\")).then(()=>actual.push(\"a\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f();"
theorem repeated_case : inspect repeated_source = some true := by kernel_rfl

private def empty_source := "var expected=[\"\",\"1\",\"2\",\"\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){return iterable[Symbol.iterator]();}};} async function f(){var p = Promise.resolve(0); actual.push(\"\"); for await(var x of toAsyncIterator([p])); actual.push(\"\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f();"
theorem empty_case : inspect empty_source = some true := by kernel_rfl

private def spare_ticks_source := "var expected=[\"a\",\"1\",\"b\",\"2\",\"c\",\"3\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){return iterable[Symbol.iterator]();}};} async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>actual.push(\"3\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f();"
theorem spare_ticks_case : inspect spare_ticks_source = some true := by kernel_rfl

private def missing_tick_source := "var expected=[\"a\",\"1\",\"b\",\"2\",\"c\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){return iterable[Symbol.iterator]();}};} async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f();"
theorem missing_tick_case : inspect missing_tick_source = some false := by kernel_rfl

private def wrong_order_source := "var expected=[\"a\",\"b\",\"1\",\"2\",\"c\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){return iterable[Symbol.iterator]();}};} async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f();"
theorem wrong_order_case : inspect wrong_order_source = some false := by kernel_rfl

private def no_constructor_source := "var expected=[\"a\",\"1\",\"b\",\"2\",\"c\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){var iter=iterable[Symbol.iterator](); return {next(){return Promise.resolve(iter.next());}};}};} async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f();"
theorem no_constructor_case : inspect no_constructor_source = some false := by kernel_rfl

private def wrong_site_source := "var expected=[\"a\",\"g\",\"1\",\"b\",\"g\",\"2\",\"c\"]; var actual=[]; async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of [p]){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f();"
theorem wrong_site_case : inspect wrong_site_source = some false := by kernel_rfl

private def catch_skipped_source := "var expected=[\"a\",\"1\",\"2\"]; var actual=[]; async function f(){var p = Promise.resolve(0); Object.defineProperty(p,'constructor',{get(){throw new Error();}}); actual.push(\"a\"); for await(var x of [p]){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); f().catch(()=>actual.push(\"d\"));"
theorem catch_skipped_case : inspect catch_skipped_source = some false := by kernel_rfl

private def early_compare_source := "var expected=[\"a\",\"1\",\"b\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){return iterable[Symbol.iterator]();}};} async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f();"
theorem early_compare_case : inspect early_compare_source = some false := by kernel_rfl

private def wrong_mode_source := "var expected=[\"a\",\"1\",\"b\",\"2\",\"c\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){return iterable[Symbol.iterator]();}};} async function f(){var p = Promise.resolve(0); Object.defineProperty(p,'constructor',{get(){throw new Error();}}); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); f().catch(()=>actual.push(\"d\"));"
theorem wrong_mode_case : inspect wrong_mode_source = none := by kernel_rfl

private def arrow_break_source := "var expected=[\"a\",\"1\",\"b\",\"2\",\"c\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){return iterable[Symbol.iterator]();}};} async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()\n=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f();"
theorem arrow_break_case : inspect arrow_break_source = none := by kernel_rfl

private def async_break_source := "var expected=[\"a\",\"1\",\"b\",\"2\",\"c\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){return iterable[Symbol.iterator]();}};} async\nfunction f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f();"
theorem async_break_case : inspect async_break_source = none := by kernel_rfl

private def adapter_break_source := "var expected=[\"a\",\"1\",\"b\",\"2\",\"c\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){return\niterable[Symbol.iterator]();}};} async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f();"
theorem adapter_break_case : inspect adapter_break_source = none := by kernel_rfl

private def getter_break_source := "var expected=[\"a\",\"1\",\"b\",\"2\",\"c\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){return iterable[Symbol.iterator]();}};} async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return\nPromise;},configurable:true,}); f();"
theorem getter_break_case : inspect getter_break_source = none := by kernel_rfl

private def throw_break_source := "var expected=[\"a\",\"1\",\"2\",\"d\"]; var actual=[]; async function f(){var p = Promise.resolve(0); Object.defineProperty(p,'constructor',{get(){throw\nnew Error();}}); actual.push(\"a\"); for await(var x of [p]){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); f().catch(()=>actual.push(\"d\"));"
theorem throw_break_case : inspect throw_break_source = none := by kernel_rfl

private def wrong_constructor_source := "var expected=[\"a\",\"1\",\"b\",\"2\",\"c\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){return iterable[Symbol.iterator]();}};} async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Object;},configurable:true,}); f();"
theorem wrong_constructor_case : inspect wrong_constructor_source = none := by kernel_rfl

private def key_source := "var expected=[\"a\",\"g\",\"g\",\"1\",\"2\",\"b\",\"g\",\"3\",\"4\",\"c\"]; var actual=[]; async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of [p]){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>actual.push(\"3\")).then(()=>actual.push(\"4\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'then',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f();"
theorem key_case : inspect key_source = none := by kernel_rfl

private def extraneous_source := "var expected=[\"a\",\"1\",\"b\",\"2\",\"c\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){return iterable[Symbol.iterator]();}};} async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f(); $DONE();"
theorem extraneous_case : inspect extraneous_source = none := by kernel_rfl

private def extra_setter_source := "var expected=[\"a\",\"1\",\"b\",\"2\",\"c\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){return iterable[Symbol.iterator]();}};} async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},set(v){},configurable:true,}); f();"
theorem extra_setter_case : inspect extra_setter_source = none := by kernel_rfl

private def malformed_own_source := "var expected=[\"a\",\"1\",\"2\",\"d\"]; var actual=[]; async function f(){var p = Promise.resolve(0); Object.defineProperty(p,'constructor',{get(){throw new TypeError();}}); actual.push(\"a\"); for await(var x of [p]){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); f().catch(()=>actual.push(\"d\"));"
theorem malformed_own_case : inspect malformed_own_source = none := by kernel_rfl

private def early_getter_source := "var expected=[\"a\",\"1\",\"b\",\"2\",\"c\"]; var actual=[]; function toAsyncIterator(iterable){return {[Symbol.asyncIterator](){return iterable[Symbol.iterator]();}};} async function f(){var p = Promise.resolve(0); actual.push(\"a\"); for await(var x of toAsyncIterator([p])){actual.push(\"b\");} actual.push(\"c\");} Promise.resolve(0).then(()=>Promise.resolve(0)).then(()=>actual.push(\"1\")).then(()=>actual.push(\"2\")).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); Object.defineProperty(Promise.prototype,'constructor',{get(){actual.push(\"g\");return Promise;},configurable:true,}); f();"
theorem early_getter_case : inspect early_getter_source = none := by kernel_rfl

private def fallback : Program := ⟨[],[],.sync,.inherited [],[],none,[]⟩
private def broken : Program := (read wrong_order_source).getD fallback
private def badResult : World :=
  (broken.run (broken.ticks.length + 6)).getD ⟨⟨.fulfilled,[],[],none,[]⟩,{}⟩

theorem broken_read : read wrong_order_source = some broken := by kernel_rfl

theorem broken_complete :
    broken.run (broken.ticks.length + 6) = some badResult := by kernel_rfl

theorem broken_report : badResult.cursor.reports = [.testError 0] := by kernel_rfl

theorem broken_refuted : ¬ broken.Passes := by
  apply Program.refute broken_complete
  intro ok
  have report := ok.2.2.2.1
  rw [broken_report] at report
  cases report

private def early : Program := (read early_compare_source).getD fallback
private def late : World :=
  (early.run (early.ticks.length + 6)).getD ⟨⟨.fulfilled,[],[],none,[]⟩,{}⟩

theorem early_compare_passes_assertion : late.cursor.observed = some early.expected := by kernel_rfl
theorem early_compare_notified : late.cursor.reports = [Async.undef] := by kernel_rfl
theorem early_compare_late_push : late.cursor.actual early = early.expected ++ [[99]] := by kernel_rfl
theorem early_compare_refuted : ¬ early.Passes := by
  have run : early.run (early.ticks.length + 6) = some late := by kernel_rfl
  apply Program.refute run
  intro ok
  have final := ok.2.2.1
  rw [early_compare_late_push] at final
  cases silent_suffix _ _ final

end JsProof.Test262.AsyncTicks.Tests

#print axioms JsProof.Test262.AsyncTicks.Tokens
#print axioms JsProof.Test262.AsyncTicks.lexAll
#print axioms JsProof.Test262.AsyncTicks.Iterator
#print axioms JsProof.Test262.AsyncTicks.Hook
#print axioms JsProof.Test262.AsyncTicks.Program
#print axioms JsProof.Test262.AsyncTicks.strings
#print axioms JsProof.Test262.AsyncTicks.adapterDefinition
#print axioms JsProof.Test262.AsyncTicks.push
#print axioms JsProof.Test262.AsyncTicks.statement
#print axioms JsProof.Test262.AsyncTicks.constructorKey
#print axioms JsProof.Test262.AsyncTicks.ownGetter
#print axioms JsProof.Test262.AsyncTicks.prototypeGetter
#print axioms JsProof.Test262.AsyncTicks.arrow
#print axioms JsProof.Test262.AsyncTicks.resolved
#print axioms JsProof.Test262.AsyncTicks.iterate
#print axioms JsProof.Test262.AsyncTicks.chain
#print axioms JsProof.Test262.AsyncTicks.parse
#print axioms JsProof.Test262.AsyncTicks.Getter
#print axioms JsProof.Test262.AsyncTicks.Site
#print axioms JsProof.Test262.AsyncTicks.Hook.getter
#print axioms JsProof.Test262.AsyncTicks.Observation
#print axioms JsProof.Test262.AsyncTicks.Observation.text
#print axioms JsProof.Test262.AsyncTicks.Subject
#print axioms JsProof.Test262.AsyncTicks.Resolution
#print axioms JsProof.Test262.AsyncTicks.resolve
#print axioms JsProof.Test262.AsyncTicks.ordinary
#print axioms JsProof.Test262.AsyncTicks.inherited
#print axioms JsProof.Test262.AsyncTicks.own_lookup
#print axioms JsProof.Test262.AsyncTicks.lookup_iff
#print axioms JsProof.Test262.AsyncTicks.abrupt_iff
#print axioms JsProof.Test262.AsyncTicks.Tag
#print axioms JsProof.Test262.AsyncTicks.Job
#print axioms JsProof.Test262.AsyncTicks.Tasks
#print axioms JsProof.Test262.AsyncTicks.Op
#print axioms JsProof.Test262.AsyncTicks.Op.apply
#print axioms JsProof.Test262.AsyncTicks.issue
#print axioms JsProof.Test262.AsyncTicks.bind_some
#print axioms JsProof.Test262.AsyncTicks.issued
#print axioms JsProof.Test262.AsyncTicks.Wait
#print axioms JsProof.Test262.AsyncTicks.Pull
#print axioms JsProof.Test262.AsyncTicks.zero
#print axioms JsProof.Test262.AsyncTicks.error
#print axioms JsProof.Test262.AsyncTicks.result
#print axioms JsProof.Test262.AsyncTicks.ready
#print axioms JsProof.Test262.AsyncTicks.Program.outer
#print axioms JsProof.Test262.AsyncTicks.Program.payload
#print axioms JsProof.Test262.AsyncTicks.awaited
#print axioms JsProof.Test262.AsyncTicks.sync
#print axioms JsProof.Test262.AsyncTicks.pull
#print axioms JsProof.Test262.AsyncTicks.direct
#print axioms JsProof.Test262.AsyncTicks.wrapped
#print axioms JsProof.Test262.AsyncTicks.first
#print axioms JsProof.Test262.AsyncTicks.abrupt
#print axioms JsProof.Test262.AsyncTicks.exhausted
#print axioms JsProof.Test262.AsyncTicks.lookups
#print axioms JsProof.Test262.AsyncTicks.initialWait
#print axioms JsProof.Test262.AsyncTicks.pull_shape
#print axioms JsProof.Test262.AsyncTicks.Mark
#print axioms JsProof.Test262.AsyncTicks.Mark.text
#print axioms JsProof.Test262.AsyncTicks.Phase
#print axioms JsProof.Test262.AsyncTicks.Cursor
#print axioms JsProof.Test262.AsyncTicks.Cursor.actual
#print axioms JsProof.Test262.AsyncTicks.Cursor.record
#print axioms JsProof.Test262.AsyncTicks.Cursor.pushed
#print axioms JsProof.Test262.AsyncTicks.World
#print axioms JsProof.Test262.AsyncTicks.competition
#print axioms JsProof.Test262.AsyncTicks.catcher
#print axioms JsProof.Test262.AsyncTicks.start
#print axioms JsProof.Test262.AsyncTicks.launch
#print axioms JsProof.Test262.AsyncTicks.Transition
#print axioms JsProof.Test262.AsyncTicks.tick
#print axioms JsProof.Test262.AsyncTicks.compare
#print axioms JsProof.Test262.AsyncTicks.unwrap
#print axioms JsProof.Test262.AsyncTicks.resume
#print axioms JsProof.Test262.AsyncTicks.recover
#print axioms JsProof.Test262.AsyncTicks.dispatch
#print axioms JsProof.Test262.AsyncTicks.pop
#print axioms JsProof.Test262.AsyncTicks.handle
#print axioms JsProof.Test262.AsyncTicks.engine
#print axioms JsProof.Test262.AsyncTicks.Program.run
#print axioms JsProof.Test262.AsyncTicks.terminal
#print axioms JsProof.Test262.AsyncTicks.World.valid
#print axioms JsProof.Test262.AsyncTicks.Program.check
#print axioms JsProof.Test262.AsyncTicks.Mark.worker
#print axioms JsProof.Test262.AsyncTicks.Mark.clock
#print axioms JsProof.Test262.AsyncTicks.work_events
#print axioms JsProof.Test262.AsyncTicks.work_silent
#print axioms JsProof.Test262.AsyncTicks.extra
#print axioms JsProof.Test262.AsyncTicks.segment
#print axioms JsProof.Test262.AsyncTicks.prior
#print axioms JsProof.Test262.AsyncTicks.Phase.path
#print axioms JsProof.Test262.AsyncTicks.packet_path
#print axioms JsProof.Test262.AsyncTicks.Inspected
#print axioms JsProof.Test262.AsyncTicks.Invariant
#print axioms JsProof.Test262.AsyncTicks.Inspected.extend
#print axioms JsProof.Test262.AsyncTicks.Invariant.record
#print axioms JsProof.Test262.AsyncTicks.launched
#print axioms JsProof.Test262.AsyncTicks.guard_true
#print axioms JsProof.Test262.AsyncTicks.tick_order
#print axioms JsProof.Test262.AsyncTicks.compare_order
#print axioms JsProof.Test262.AsyncTicks.unwrap_order
#print axioms JsProof.Test262.AsyncTicks.resume_order
#print axioms JsProof.Test262.AsyncTicks.recover_order
#print axioms JsProof.Test262.AsyncTicks.advanced
#print axioms JsProof.Test262.AsyncTicks.handled
#print axioms JsProof.Test262.AsyncTicks.followed
#print axioms JsProof.Test262.AsyncTicks.queue
#print axioms JsProof.Test262.AsyncTicks.Execution
#print axioms JsProof.Test262.AsyncTicks.Program.Passes
#print axioms JsProof.Test262.AsyncTicks.Program.sound
#print axioms JsProof.Test262.AsyncTicks.Program.checked
#print axioms JsProof.Test262.AsyncTicks.Execution.deterministic
#print axioms JsProof.Test262.AsyncTicks.Execution.replay
#print axioms JsProof.Test262.AsyncTicks.Program.refute
#print axioms JsProof.Test262.AsyncTicks.silent_suffix
#print axioms JsProof.Test262.AsyncTicks.Post
#print axioms JsProof.Test262.AsyncTicks.Execution.effects
#print axioms JsProof.Test262.AsyncTicks.Program.postcondition
#print axioms JsProof.Test262.AsyncTicks.Post.inherited
#print axioms JsProof.Test262.AsyncTicks.Post.own
#print axioms JsProof.Test262.AsyncTicks.Pass
#print axioms JsProof.Test262.AsyncTicks.pass
#print axioms JsProof.Test262.AsyncTicks.Pass.effects
#print axioms JsProof.Test262.AsyncTicks.Tests.direct_case
#print axioms JsProof.Test262.AsyncTicks.Tests.wrapped_case
#print axioms JsProof.Test262.AsyncTicks.Tests.adapter_case
#print axioms JsProof.Test262.AsyncTicks.Tests.caught_case
#print axioms JsProof.Test262.AsyncTicks.Tests.repeated_case
#print axioms JsProof.Test262.AsyncTicks.Tests.empty_case
#print axioms JsProof.Test262.AsyncTicks.Tests.spare_ticks_case
#print axioms JsProof.Test262.AsyncTicks.Tests.missing_tick_case
#print axioms JsProof.Test262.AsyncTicks.Tests.wrong_order_case
#print axioms JsProof.Test262.AsyncTicks.Tests.no_constructor_case
#print axioms JsProof.Test262.AsyncTicks.Tests.wrong_site_case
#print axioms JsProof.Test262.AsyncTicks.Tests.catch_skipped_case
#print axioms JsProof.Test262.AsyncTicks.Tests.early_compare_case
#print axioms JsProof.Test262.AsyncTicks.Tests.wrong_mode_case
#print axioms JsProof.Test262.AsyncTicks.Tests.arrow_break_case
#print axioms JsProof.Test262.AsyncTicks.Tests.async_break_case
#print axioms JsProof.Test262.AsyncTicks.Tests.adapter_break_case
#print axioms JsProof.Test262.AsyncTicks.Tests.getter_break_case
#print axioms JsProof.Test262.AsyncTicks.Tests.throw_break_case
#print axioms JsProof.Test262.AsyncTicks.Tests.wrong_constructor_case
#print axioms JsProof.Test262.AsyncTicks.Tests.key_case
#print axioms JsProof.Test262.AsyncTicks.Tests.extraneous_case
#print axioms JsProof.Test262.AsyncTicks.Tests.extra_setter_case
#print axioms JsProof.Test262.AsyncTicks.Tests.malformed_own_case
#print axioms JsProof.Test262.AsyncTicks.Tests.early_getter_case
#print axioms JsProof.Test262.AsyncTicks.Tests.broken_read
#print axioms JsProof.Test262.AsyncTicks.Tests.broken_complete
#print axioms JsProof.Test262.AsyncTicks.Tests.broken_report
#print axioms JsProof.Test262.AsyncTicks.Tests.broken_refuted
#print axioms JsProof.Test262.AsyncTicks.Tests.early_compare_passes_assertion
#print axioms JsProof.Test262.AsyncTicks.Tests.early_compare_notified
#print axioms JsProof.Test262.AsyncTicks.Tests.early_compare_late_push
#print axioms JsProof.Test262.AsyncTicks.Tests.early_compare_refuted

import Test262DynamicMeta
import Test262Reflexivity
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 5500000

namespace JsProof.Test262.DynamicMeta.Tests

private def make := "const q=import(import.meta);assert.sameValue(Promise.resolve(q),q);"
private def testKey (key : String) := "!Object.prototype.hasOwnProperty.call(import.meta," ++ key ++ ")"
private def cond (symbol : String) := "if(" ++ testKey "'toString'" ++ "&&" ++
  testKey "'valueOf'" ++ "&&" ++ testKey symbol ++ "){"
private def first := make ++ cond "Symbol.toPrimitive"
private def after := "=>assert.sameValue(e.constructor,TypeError)).then($DONE,$DONE);}else{$DONE();}"
private def item (src : String) : List Modules.File := [⟨"./entry.js",src⟩]
private def text := first ++ "q.catch(e" ++ after

theorem positive : Pass (item text) := sound (by kernel_rfl)
theorem symbol_key : check (item (make ++ cond "'toPrimitive'" ++ "q.catch(e" ++ after)) =
    false := by kernel_rfl
theorem missing_else : check (item (first ++
    "q.catch(e=>assert.sameValue(e.constructor,TypeError)).then($DONE,$DONE);}")) = false :=
  by kernel_rfl

theorem mismatched_handler : check (item (first ++ "q.catch(x" ++ after)) = false := by kernel_rfl
theorem wrong_promise : check (item (first ++ "other.catch(e" ++ after)) = false := by kernel_rfl
theorem split_arrow : check (item (first ++ "q.catch(e/*\n*/" ++ after)) = false := by kernel_rfl
theorem extra_job : check (item (text ++ "$DONE();")) = false := by kernel_rfl
theorem additional_dependency :
    check (item text ++ [⟨"./more.js",""⟩]) = false := by kernel_rfl

open DynamicActive.Intrinsic (key conversion)
private def extra : Store :=
  ⟨[{properties := [(key "url",.fresh (.object 0))]}],()⟩
private def overridden : Store :=
  ⟨[{properties := [(key "toString",.fresh (.object 0))]}],()⟩

theorem host_url :
    Objects.Conversion.Exotic.run conversion 0 extra (some .string) (.object 0) =
      some (.typeError,extra) :=
  blocked (o := {properties := [(key "url",.fresh (.object 0))]}) rfl rfl rfl

theorem host_method : missing overridden 0 = some false := by kernel_rfl
theorem no_subscription : announce listening = none := by kernel_rfl
theorem no_recovery : recover ⟨failed "demo",rejected⟩ = none := by kernel_rfl


end JsProof.Test262.DynamicMeta.Tests

#print axioms JsProof.Test262.DynamicMeta.Store
#print axioms JsProof.Test262.DynamicMeta.noOwn
#print axioms JsProof.Test262.DynamicMeta.missing
#print axioms JsProof.Test262.DynamicMeta.Absent
#print axioms JsProof.Test262.DynamicMeta.noOwn_iff
#print axioms JsProof.Test262.DynamicMeta.missing_iff
#print axioms JsProof.Test262.DynamicMeta.null_lookup
#print axioms JsProof.Test262.DynamicMeta.cannot_convert
#print axioms JsProof.Test262.DynamicMeta.blocked
#print axioms JsProof.Test262.DynamicMeta.typeCtor
#print axioms JsProof.Test262.DynamicMeta.typeProto
#print axioms JsProof.Test262.DynamicMeta.initial
#print axioms JsProof.Test262.DynamicMeta.fresh
#print axioms JsProof.Test262.DynamicMeta.failed
#print axioms JsProof.Test262.DynamicMeta.Reaction
#print axioms JsProof.Test262.DynamicMeta.Pool
#print axioms JsProof.Test262.DynamicMeta.Pending
#print axioms JsProof.Test262.DynamicMeta.failure
#print axioms JsProof.Test262.DynamicMeta.issue
#print axioms JsProof.Test262.DynamicMeta.rejected
#print axioms JsProof.Test262.DynamicMeta.pending
#print axioms JsProof.Test262.DynamicMeta.Created
#print axioms JsProof.Test262.DynamicMeta.created
#print axioms JsProof.Test262.DynamicMeta.absentAt
#print axioms JsProof.Test262.DynamicMeta.condition
#print axioms JsProof.Test262.DynamicMeta.cache_hits
#print axioms JsProof.Test262.DynamicMeta.selected
#print axioms JsProof.Test262.DynamicMeta.attach
#print axioms JsProof.Test262.DynamicMeta.beginScript
#print axioms JsProof.Test262.DynamicMeta.listening
#print axioms JsProof.Test262.DynamicMeta.listened
#print axioms JsProof.Test262.DynamicMeta.recover
#print axioms JsProof.Test262.DynamicMeta.recovered
#print axioms JsProof.Test262.DynamicMeta.Report
#print axioms JsProof.Test262.DynamicMeta.announce
#print axioms JsProof.Test262.DynamicMeta.finalReport
#print axioms JsProof.Test262.DynamicMeta.drive
#print axioms JsProof.Test262.DynamicMeta.Handled
#print axioms JsProof.Test262.DynamicMeta.handled
#print axioms JsProof.Test262.DynamicMeta.no_pending
#print axioms JsProof.Test262.DynamicMeta.Program
#print axioms JsProof.Test262.DynamicMeta.initPromise
#print axioms JsProof.Test262.DynamicMeta.identityCheck
#print axioms JsProof.Test262.DynamicMeta.property
#print axioms JsProof.Test262.DynamicMeta.branch
#print axioms JsProof.Test262.DynamicMeta.hook
#print axioms JsProof.Test262.DynamicMeta.parse
#print axioms JsProof.Test262.DynamicMeta.read
#print axioms JsProof.Test262.DynamicMeta.Parsed
#print axioms JsProof.Test262.DynamicMeta.parsed
#print axioms JsProof.Test262.DynamicMeta.Entry
#print axioms JsProof.Test262.DynamicMeta.projection
#print axioms JsProof.Test262.DynamicMeta.World
#print axioms JsProof.Test262.DynamicMeta.World.start
#print axioms JsProof.Test262.DynamicMeta.install
#print axioms JsProof.Test262.DynamicMeta.stored
#print axioms JsProof.Test262.DynamicMeta.initializeConst
#print axioms JsProof.Test262.DynamicMeta.sync
#print axioms JsProof.Test262.DynamicMeta.model
#print axioms JsProof.Test262.DynamicMeta.active
#print axioms JsProof.Test262.DynamicMeta.stored_here
#print axioms JsProof.Test262.DynamicMeta.single
#print axioms JsProof.Test262.DynamicMeta.tdz
#print axioms JsProof.Test262.DynamicMeta.executes
#print axioms JsProof.Test262.DynamicMeta.Consistent
#print axioms JsProof.Test262.DynamicMeta.throughout
#print axioms JsProof.Test262.DynamicMeta.Result
#print axioms JsProof.Test262.DynamicMeta.verify
#print axioms JsProof.Test262.DynamicMeta.check
#print axioms JsProof.Test262.DynamicMeta.Ready
#print axioms JsProof.Test262.DynamicMeta.prepared
#print axioms JsProof.Test262.DynamicMeta.Pass
#print axioms JsProof.Test262.DynamicMeta.sound
#print axioms JsProof.Test262.DynamicMeta.Ready.observed
#print axioms JsProof.Test262.DynamicMeta.Tests.positive
#print axioms JsProof.Test262.DynamicMeta.Tests.symbol_key
#print axioms JsProof.Test262.DynamicMeta.Tests.missing_else
#print axioms JsProof.Test262.DynamicMeta.Tests.mismatched_handler
#print axioms JsProof.Test262.DynamicMeta.Tests.wrong_promise
#print axioms JsProof.Test262.DynamicMeta.Tests.split_arrow
#print axioms JsProof.Test262.DynamicMeta.Tests.extra_job
#print axioms JsProof.Test262.DynamicMeta.Tests.additional_dependency
#print axioms JsProof.Test262.DynamicMeta.Tests.host_url
#print axioms JsProof.Test262.DynamicMeta.Tests.host_method
#print axioms JsProof.Test262.DynamicMeta.Tests.no_subscription
#print axioms JsProof.Test262.DynamicMeta.Tests.no_recovery

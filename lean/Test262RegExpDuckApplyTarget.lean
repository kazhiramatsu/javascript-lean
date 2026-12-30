import Test262RegExpDuckSearch
import Test262RegExpSubstitutionRun
import ObjectApplyArguments

/-! Both intrinsic methods are retrieved before entering the outer
loop. Reflect.apply receives only one actual argument. Replacement
therefore uses undefined, including ToString and the renderer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3900000
namespace JsProof.Test262.RegExpDuckApply
open Objects
open Values (Text Number)
open StringScripts (World State)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpDuck (Instance construct Constructed constructed dispatch basePaths initial
  reflectId applyId flag FlagRead flag_read advances Advances advances_read
  Completed completed finished)
open RegExpExecMatrix (Row Signed Hook setup Prepared prepared)
open RegExpIterator (globalId)
open RegExpExec (lastKey)
open PrimitiveHome (key)

inductive Method where
  | matching
  | replacing
  deriving Repr, Lean.ToExpr

def Method.id : Method → ObjectId
  | .matching => StringFlags.matcher
  | .replacing => StringFlags.replace

def lookups : List Lookup :=
  basePaths ++ RegExpMatch.symbol "match" Symbols.Constant.matching.id ++
    [⟨StringFlags.prototype,StringScripts.matchKey,.object StringFlags.matcher⟩] ++
  basePaths ++ RegExpMatch.symbol "replace" Symbols.Constant.replace.id ++
    [⟨StringFlags.prototype,StringFlags.replacementKey,.object StringFlags.replace⟩]

def applyPaths : List Lookup :=
  [⟨globalId,key "Reflect",.object reflectId⟩,⟨reflectId,key "apply",.object applyId⟩]

theorem targets : Resolved (initial true) lookups ∧
    StringScripts.matchKey = .symbol Symbols.Constant.matching.id ∧
    StringFlags.replacementKey = .symbol Symbols.Constant.replace.id :=
  ⟨resolved rfl,rfl,rfl⟩

def library (x : Instance) (hook : Option Hook) : Objects.RegExpMatches.Ops State :=
  ⟨dispatch x hook,StringFlags.accessor,1,fun s => s.length+2⟩

def invoke (x : Instance) (hook : Option Hook) (method : Method) : FunctionDispatch.Invoke State :=
  fun h i recv args =>
    match args with
    | [arg] => if i = method.id ∧ recv = .object x.id then
        match method with
        | .matching => Objects.RegExpMatches.run (library x hook) h recv arg
        | .replacing => RegExpSubstitution.applyCall (library x hook) h recv arg .undef
      else none
    | _ => none

def Called (x : Instance) (hook : Option Hook) (method : Method)
    (h : World) (s : Text) (out : Outcome State Objects.Value) :=
  match method with
  | .matching => Objects.RegExpMatches.Executed (library x hook) h (.object x.id) (.primitive (.text s)) out
  | .replacing => RegExpSubstitution.Applied (library x hook) h (.object x.id)
      (.primitive (.text s)) .undef out

theorem called (ok : invoke x hook method h method.id (.object x.id) [.primitive (.text s)] = some out) :
    Called x hook method h s out := by
  unfold invoke at ok
  dsimp only at ok
  rw [ite_eq_left (show method.id = method.id ∧ Objects.Value.object x.id = .object x.id from ⟨rfl,rfl⟩)] at ok
  cases method with
  | matching => exact Objects.RegExpMatches.run_iff.mp ok
  | replacing => exact RegExpSubstitution.applied_iff.mp ok

end JsProof.Test262.RegExpDuckApply

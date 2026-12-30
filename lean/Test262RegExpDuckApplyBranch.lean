import Test262RegExpDuckApplyArguments

/-! The callback starts with called=false, requires it to remain
false until the unique conversion, writes true and locks the original
outer object, even during a delegated intrinsic invocation. The
expectations do not enter the callback or the target. -/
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

structure Effect where
  assigned : Signed
  stickyEnd : Signed
  plainEnd : Signed
  deriving Lean.ToExpr

def body (e : Effect) : RegExpExecMatrix.Body :=
  ⟨false,false,true,e.assigned,⟨false,0⟩,false⟩

inductive Scenario where
  | basic
  | fixed
  | changing (e : Effect)
  deriving Lean.ToExpr

def mode : Scenario → RegExpExecMatrix.Mode
  | .basic => .basic
  | .fixed => .fixed
  | .changing e => .changing (body e)

structure Observation where
  throws : Bool
  called : Option Bool
  cursor : Number

def branch (r : Row) (x : Instance) (h : World) :
    Scenario → Option (Observation × World)
  | .basic => some (⟨false,none,r.result.value⟩,h)
  | .fixed => do
    let (b,t) ← advances x h
    return (⟨b,none,r.cursor.value⟩,t)
  | .changing e => do
    let (sticky,t) ← flag x h .sticky
    if sticky then
      return (⟨true,some true,e.stickyEnd.value⟩,t)
    else
      let (global,u) ← flag x t .global
      if global then return (⟨false,some false,r.result.value⟩,u)
      else return (⟨false,some true,e.plainEnd.value⟩,u)

inductive Branch (r : Row) (x : Instance) (h : World) :
    Scenario → Observation → World → Prop where
  | basic : Branch r x h .basic ⟨false,none,r.result.value⟩ h
  | fixed : Advances x h b t → Branch r x h .fixed ⟨b,none,r.cursor.value⟩ t
  | sticky : FlagRead x h .sticky true t →
      Branch r x h (.changing e) ⟨true,some true,e.stickyEnd.value⟩ t
  | global : FlagRead x h .sticky false t → FlagRead x t .global true u →
      Branch r x h (.changing e) ⟨false,some false,r.result.value⟩ u
  | plain : FlagRead x h .sticky false t → FlagRead x t .global false u →
      Branch r x h (.changing e) ⟨false,some true,e.plainEnd.value⟩ u

theorem observed (ok : branch r x h m = some (o,u)) : Branch r x h m o u := by
  cases m with
  | basic => cases ok; exact .basic
  | fixed =>
    obtain ⟨⟨_,_⟩,yes,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .fixed (advances_read yes)
  | changing e =>
    obtain ⟨⟨s,_⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    cases s with
    | true => cases rest; exact .sticky (flag_read first)
    | false =>
      dsimp only at rest
      rw [ite_eq_right (show ¬ false = true by decide)] at rest
      obtain ⟨⟨g,_⟩,second,done⟩ := Assign.bind_some_iff.mp rest
      cases g with
      | false => cases done; exact .plain (flag_read first) (flag_read second)
      | true => cases done; exact .global (flag_read first) (flag_read second)

end JsProof.Test262.RegExpDuckApply

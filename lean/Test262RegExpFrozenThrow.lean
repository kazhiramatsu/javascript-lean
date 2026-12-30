import Test262RegExpFrozenProbe

/-! The TypeError is the rejected strict write, reached even on
a miss. The proof of each invocation identifies the whole heap at
abrupt completion with the heap at the start of the call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpFrozen
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpCursor (Context Method)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpSteps (ops)
open RegExpCursor (call argument invoke Invoked Called)
open RegExpStrictReset (kind)

def valid (x : Context) (s : Text) :=
  x.code.stateful && Strings.allowed s && RegExpCore.supported x.code s

theorem denied {x : Context} (node : Installed h x.id) (ok : valid x s = true)
    (intrinsic : (Method.exec.lookup x.id).Read h) (m : Method) :
    call x m h (RegExpTemplate.text s) = some (.typeError,h) := by
  obtain ⟨both,support⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨stateful,allowed⟩ := Bool.and_eq_true_iff.mp both
  have arg := Strings.allowed_iff.mp allowed
  have locked : RegExpReset.Barrier h x.id (.primitive (.number .posZero)) :=
    ⟨frozen,false,false,node,properties.1⟩
  have enough : 0 < ops.fuel := by decide
  cases m with
  | exec =>
    change call x .exec h (Strings.Composition.text s) = _
    rw [call,RegExpCore.readonly_exec x.branded arg enough stateful support locked]
    rfl
  | test =>
    have hit : RegExpUnit.test x.library h (.object x.id) (RegExpTemplate.text s) =
        some (.typeError,h) :=
      RegExpCore.readonly_test (fn := StringMatchIterator.builtinExec)
        x.branded arg enough stateful support locked intrinsic
    rw [call,hit];rfl

def attempt (x : Context) (m : Method) (s : Text) (h : World) : Option World := do
  if kind.check h && valid x s && (Method.exec.lookup x.id).check h then
    let (.typeError,t) ← invoke x m h (argument s) | none
    return t
  else none

structure Threw (x : Context) (m : Method) (s : Text) (h t : World) : Prop where
  error : kind.Read h
  checks : valid x s = true
  builtin : (Method.exec.lookup x.id).Read h
  invoked : Invoked x m h (argument s) (.typeError,t)
  unchanged : t = h

theorem threw {x : Context} (node : Installed h x.id) (ok : attempt x m s h = some t) :
    Threw x m s h t := by
  unfold attempt at ok
  split at ok
  next good =>
    obtain ⟨both,exec⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨err,checked⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp ok
    split at done
    next =>
      cases done
      have ran := RegExpCursor.invoked hit
      have builtin := Lookup.read exec
      refine ⟨Lookup.read err,checked,builtin,ran,?_⟩
      obtain ⟨_,_,_,arg,called⟩ := ran
      cases arg
      have failed := RegExpCursor.call_iff.mpr called
      change call x m h (RegExpTemplate.text s) = some (.typeError,t) at failed
      rw [denied node checked builtin m] at failed
      exact (congrArg Prod.snd (Option.some.inj failed)).symm
    next => cases done
  next => cases ok

end JsProof.Test262.RegExpFrozen

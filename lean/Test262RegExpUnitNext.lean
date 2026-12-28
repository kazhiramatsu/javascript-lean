import ObjectRegExpUnitDispatch
import Test262RegExpMatchPoisonRun

/-! A matcher and its generator have independently allocated identities.
Native matching uses the matcher's own flags. Yield and suspension
use the flags captured earlier by the generator. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSteps
open Objects
open Values (Text)
open StringScripts (World State getter)
open RegExpActions (Reply value advanceSite)
open RegExpUnit (Code Atom)
open RegExpExec (Phase)

def atom : Text → Option Atom
  | [92,119] => some .wordChar
  | [92,100] => some .digit
  | [46] => some (.dot false)
  | [u] => if RegExpMatch.simpleUnit u then some (.literal u) else none
  | _ => none

def compile (m : RegExpMatchAll.Matcher) : Option Code := do
  let a ← atom (← m.pattern)
  let flags ← m.flags
  guard (flags = [] ∨ flags = [103] ∨ flags = [121])
  return ⟨a,decide (flags = [103]),decide (flags = [121])⟩

def ops : RegExpUnit.Ops State := ⟨StringCalls.ops,getter,getter,3,1⟩

def slots (m : RegExpMatchAll.Matcher) (i : ObjectId) :=
  if i = m.id then compile m else none

def dispatch (m : RegExpMatchAll.Matcher) :=
  RegExpUnit.dispatch ops (slots m) StringMatchIterator.builtinExec

theorem intrinsic {m : RegExpMatchAll.Matcher} (slot : compile m = some c)
    (read : RegExpExec.Read (dispatch m) h m.id RegExpExec.execKey
      (.normal (.object StringMatchIterator.builtinExec),t)) :
    RegExpExec.run (dispatch m) h m.id s = RegExpUnit.run ops c t m.id s := by
  exact RegExpUnit.dynamic read (by rw [slots,ite_eq_left rfl,slot])

theorem same_array (s : Text) (i u : Nat) :
    RegExpUnit.array 1 s i u = RegExpWord.array s i u := rfl

def next (q : RegExpMatchAll.Result) (phase : Phase) (h : World) : Option Reply := do
  let t ← StringTrim.locate advanceSite h (.object q.id)
  let (.normal o,u) ← RegExpExec.request (dispatch q.matcher) q.request t phase | none
  let (i,w) := IteratorResult.create u 0 (value o) o.isNone
  return ⟨o,RegExpExec.continuation q.request (.normal o),i,w⟩

structure Returned (q : RegExpMatchAll.Result) (phase : Phase) (h : World) (r : Reply) : Prop where
  validated : IteratorObjects.accepts q.id (.object q.id) = true
  applied : ∃ t u, StringMethodLoan.Resolved advanceSite h (.object q.id) t ∧
    RegExpExec.Requested (dispatch q.matcher) q.request t phase (.normal r.result,u) ∧
    IteratorResult.Created u 0 (value r.result) r.result.isNone r.id r.heap
  captured : r.phase = RegExpExec.continuation q.request (.normal r.result)

theorem returned (ok : next q phase h = some r) : Returned q phase h r := by
  obtain ⟨t,lookup,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,u⟩,req,rest⟩ := Assign.bind_some_iff.mp rest
  cases c with
  | typeError | throwValue => cases rest
  | normal o =>
    cases rest
    exact ⟨IteratorObjects.accepts_iff.mpr rfl,
      ⟨t,u,StringTrim.located lookup,RegExpExec.request_iff.mp req,IteratorResult.created u 0
        (value o) o.isNone⟩,rfl⟩

theorem Returned.observed (ran : Returned q phase h r) :
    RegExpActions.Observed r r.result r.result.isNone := by
  obtain ⟨_,_,_,_,fresh⟩ := ran.applied
  exact ⟨rfl,rfl,(fresh.reads getter).1,(fresh.reads getter).2⟩

theorem Returned.suspend (ran : Returned q phase h r) (hit : r.result = some i)
    (single : q.request.global = false) : r.phase = .afterSingle := by
  rw [ran.captured,hit,RegExpExec.continuation,single]
  rfl

end JsProof.Test262.RegExpSteps

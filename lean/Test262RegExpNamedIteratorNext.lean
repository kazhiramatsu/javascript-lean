import Test262RegExpNamedIteratorEntry

/-! Dispatch only on the matched clone. The iterator observes both
properties of every fresh reply including the final undefined value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpNamedIterator
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open RegExpMatchAll renaming Result → Iterator
open RegExpNamedSeparator (Literal)
open RegExpTemplate (text)
open RegExpActions (Reply value advanceSite)
open StringMatchIterator (builtinExec)
open RegExpExec (Phase)

def slots (x : Site) (q : Iterator) (i : ObjectId) : Option Literal :=
  if i = q.matcher.id ∧ q.matcher.pattern = some x.raw ∧ q.matcher.flags = some [103]
  then some x.pattern else none

def dispatchExec (x : Site) (q : Iterator) :=
  RegExpDynamic.dispatch RegExpNames.run RegExpSteps.ops (slots x q) builtinExec

theorem selected (link : Linked x s q) : slots x q q.matcher.id = some x.pattern :=
  ite_eq_left ⟨rfl,link.pattern,link.flags⟩

theorem named_exec (link : Linked x s q)
    (lookup : RegExpExec.Read (dispatchExec x q) h q.matcher.id RegExpExec.execKey
      (.normal (.object builtinExec),t)) :
    RegExpExec.Executes (dispatchExec x q) h q.matcher.id q.source out ↔
      RegExpNames.Executed RegExpSteps.ops x.pattern t q.matcher.id s out := by
  rw [← RegExpExec.run_iff,dispatchExec,RegExpDynamic.dynamic _ lookup (selected link),
    RegExpNames.run_iff,link.subject]

def next (x : Site) (q : Iterator) (phase : Phase) (h : World) : Option Reply := do
  let t ← StringTrim.locate advanceSite h (.object q.id)
  let (.normal o,u) ← RegExpExec.request (dispatchExec x q) q.request t phase | none
  let (i,w) := IteratorResult.create u 0 (value o) o.isNone
  return ⟨o,RegExpExec.continuation q.request (.normal o),i,w⟩

structure Returned (x : Site) (q : Iterator) (phase : Phase) (h : World) (r : Reply) : Prop where
  validated : IteratorObjects.accepts q.id (.object q.id) = true
  applied : ∃ t u, StringMethodLoan.Resolved advanceSite h (.object q.id) t ∧
    RegExpExec.Requested (dispatchExec x q) q.request t phase (.normal r.result,u) ∧
    IteratorResult.Created u 0 (value r.result) r.result.isNone r.id r.heap
  captured : r.phase = RegExpExec.continuation q.request (.normal r.result)
  observed : RegExpActions.Observed r r.result r.result.isNone

theorem returned (ok : next x q phase h = some r) : Returned x q phase h r := by
  obtain ⟨t,lookup,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,u⟩,req,rest⟩ := Assign.bind_some_iff.mp rest
  cases c with
  | typeError | throwValue => cases rest
  | normal o =>
    cases rest
    have fresh := IteratorResult.created u 0 (value o) o.isNone
    exact ⟨IteratorObjects.accepts_iff.mpr rfl,
      ⟨t,u,StringTrim.located lookup,RegExpExec.request_iff.mp req,fresh⟩,rfl,
      ⟨rfl,rfl,(fresh.reads getter).1,(fresh.reads getter).2⟩⟩

end JsProof.Test262.RegExpNamedIterator

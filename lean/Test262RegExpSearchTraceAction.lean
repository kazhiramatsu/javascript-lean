import Test262RegExpSearchTraceCalls

/-! Subject and method lookup precede the search. The two assertions
read actual bindings after the result was committed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpSearchTrace
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpCartesian (loadText loaded)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)

def library (p : Header) (s : Site) : RegExpExec.Ops State where
  strings := { RegExpSteps.ops.strings with
    conversion := ⟨StringScripts.lookup,fun _ v => decide (v = .object s.method),call p s⟩ }
  getter := access p s
  setter := write p s
  fuel := 3
  branded _ _ := false
  builtin _ _ _ := none

def response (p : Header) (s : Site) :=
  RegExpQueryResult.proxies (hooks p s.base) getter

def path (p : Header) (s : Site) :=
  RegExpProtocol.Kind.search.loan ++ [global p.names.receiver s.receiver,
    binding p.names.subject (text p.subject)]

def search (p : Header) (s : Site) (h : World) : Option World := do
  guard <| resolve h (path p s)
  let (.normal v,t) ← RegExpQueryResult.run (library p s) (response p s)
    h (.object s.receiver) (text p.subject) | none
  place t p.names.answer v

def Searched (p : Header) (s : Site) (h u : World) :=
  Resolved h (path p s) ∧ ∃ v t,
    RegExpQueryResult.Executed (library p s) (response p s)
      h (.object s.receiver) (text p.subject) (.normal v,t) ∧
    Placed t p.names.answer v u

theorem searched (ok : search p s h = some u) : Searched p s h u := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  split at d
  next _ _ eq =>
    cases eq
    exact ⟨resolved (GeneratorMeta.guarded a),_,_,RegExpQueryResult.run_iff.mp c,placed d⟩
  next => cases d

def observe (p : Header) (x : Row) (h : World) : Option Unit := do
  guard <| resolve h [binding p.names.answer (numeric x.answer)]
  let log ← loadText h p.names.log
  let expected ← plus x.start x.rest
  guard (decide (log = expected))

def Seen (p : Header) (x : Row) (h : World) :=
  Resolved h [binding p.names.answer (numeric x.answer)] ∧ ∃ log,
    (binding p.names.log (text log)).Read h ∧ Added x.start x.rest log

theorem seen (ok : observe p x h = some y) : Seen p x h := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨log,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨expected,e,f⟩ := Assign.bind_some_iff.mp d
  have eq : log = expected := of_decide_eq_true (GeneratorMeta.guarded f)
  subst expected
  exact ⟨resolved (GeneratorMeta.guarded a),_,loaded c,added e⟩

end JsProof.Test262.RegExpSearchTrace

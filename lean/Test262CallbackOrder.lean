import Test262CallbackOrderParse

/-!
Retain both the strict and ordinary call forms. The source witnesses expose stable ordering for every comparator schedule, the complete in-place postcondition and both inherited toString calls on their successive heaps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallbackOrder
open Objects
open GeneratorMeta (V num key fn ascii unpack repack)
open FunctionReturn (Frame enter)
open Values (Number Text)
open SortScripts (Realm State)
open Objects.ArraySort (Keyer SortKey le)

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,check_iff.mpr ok⟩

theorem Pass.after {strict src} (ok : Pass strict src) :
    ∃ ts p s u o, LexedWith lex strict src ts ∧ Read.script ts = some (p,[]) ∧
      setup p.input = some s ∧ Guaranteed strict (elements p.input) (elements p.expected) ∧
      ArraySort.invoke s.ops s.heap s.request p.input.length = some (.normal (.object s.array),u) ∧
      u.node s.array = some o ∧ Arrays.lengthOf o = some (p.expected.length,true) ∧
      o.prototype = some ArrayScripts.arrayProto ∧
      ∀ j, j < p.expected.length → o.own (Assign.indexKey j) =
        (Arrays.slot (slots p.expected) j).map Descriptor.fresh := by
  obtain ⟨ts,p,tokens,parsed,s,u,_,_,_,_,_,start,sorted,kept,_⟩ := ok
  obtain ⟨o,storedAt,rest⟩ := retained kept
  exact ⟨ts,p,s,u,o,tokens,parse_iff.mp parsed,start,sorted.result strict,
    sorted.invoke,storedAt,rest⟩

theorem Pass.rendered {strict src} (ok : Pass strict src) :
    ∃ ts p s u text t i w finalState left right,
      LexedWith lex strict src ts ∧ parse ts = some p ∧ setup p.input = some s ∧
      Wrote s p.input p.expected u ∧
      Get SearchEffects.total u s.array JoinScripts.Method.stringify.key (.object s.array)
        u.nodes.length (.normal (.object JoinScripts.Method.stringify.slot),left) ∧
      ArrayJoin.Stringifies dispatch left (.object s.array) (.normal (.primitive (.text text)),t) ∧
      literal t p.expected = some (i,w) ∧
      Get SearchEffects.total w i JoinScripts.Method.stringify.key (.object i)
        w.nodes.length (.normal (.object JoinScripts.Method.stringify.slot),right) ∧
      ArrayJoin.Stringifies dispatch right (.object i)
        (.normal (.primitive (.text text)),finalState) := by
  obtain ⟨ts,p,tokens,parsed,s,u,text,t,i,w,finalState,start,sorted,_,a,more,b⟩ := ok
  obtain ⟨left,read,one⟩ := CallbackOrder.rendered a
  obtain ⟨right,grab,two⟩ := CallbackOrder.rendered b
  exact ⟨ts,p,s,u,text,t,i,w,finalState,left,right,tokens,parsed,start,sorted,read,
    one,more,grab,two⟩

end JsProof.Test262.CallbackOrder

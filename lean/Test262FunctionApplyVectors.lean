import Test262FunctionApplyVectorsRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionApplyVectors

theorem plain_join {a b} (ha : plain a = true) (hb : plain b = true) :
    plain (a ++ b) = true := by
  unfold plain FunctionCallVectors.plain ArgumentLengthView.plain FunctionProxyMetadata.plain at *
  rw [SmScanner.bytes_append,List.all_append,ha,hb]
  rfl

theorem plain_before {a : SmScanner.Piece} {b} (ha : plain a.text = true)
    (hb : plain b = true) : plain (a.before b) = true := by
  apply plain_join ha
  unfold SmScanner.Piece.gap
  split
  · exact plain_join (a:="\n") rfl hb
  · exact hb

open Objects
open Assign (indexKey)
open FunctionSurface (num)

theorem inherited {p h} (ok : install p = some h) :
    Get (getSlot p) h 4 (indexKey 2) (.object 4) 2 (.normal (num p.number),h) := by
  unfold install at ok
  cases ok
  apply get_iff.mpr
  rfl'

theorem recorded {slot h v t} (ok : note slot h = (.normal v,t)) :
    v = num slot.value ∧ JSONForwardWrite.Pushed h h.extra.steps (.primitive (.text slot.mark)) t := by
  unfold note at ok
  split at ok
  next u pushed =>
    cases ok
    exact ⟨rfl,appended pushed⟩
  next => cases ok

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, strict = false ∧ LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) : Pass false (script false src) :=
  ⟨ts,p,rfl,lexedWith lexAll joined comment lex false,parsed,verified accepted⟩

end JsProof.Test262.FunctionApplyVectors

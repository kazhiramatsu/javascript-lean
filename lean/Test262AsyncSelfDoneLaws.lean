import Test262AsyncSelfDoneCall

/-!
For every accepted native input, the listener job goes behind every older job. No synchronous listener action changes either call log. A successful array comparison tests the stored identities in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelfDone
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)
open Async (Outcome Job)

theorem legalValue {x v} (ok : encode x = some v) (reject : Bool) :
    (if reject then (Outcome.rejected v) else .fulfilled v).supported = true := by
  cases x <;> cases ok <;> cases reject <;> rfl

theorem attach_ready {i k s d t r} (ok : attach i k s = some (d,t))
    (ready : s.jobs.lookup i = some (.settled r)) (lt : i < s.jobs.fresh) :
    t.jobs.queue = s.jobs.queue ++ [((k,d),r)] ∧
    t.jobs.unhandled = s.jobs.unhandled.erase i ∧ t.calls = s.calls ∧ t.host = s.host := by
  obtain ⟨u,sub,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  have ready' : (reserve s).2.jobs.lookup i = some (.settled r) :=
    (s.jobs.alloc_preserves i lt).trans ready
  have hit := appended sub ready'
  exact ⟨hit.1,hit.2.1,hit.2.2.2⟩

theorem fresh_then {s : State} {r k d t} (ok : r.supported = true)
    (res : settle (reserve s).1 r (reserve s).2 = some u)
    (sub : attach (reserve s).1 k u = some (d,t)) :
    t.jobs.queue = s.jobs.queue ++ [((k,d),r)] ∧
    t.calls = s.calls ∧ t.host = s.host := by
  obtain ⟨j,settled,last⟩ := Assign.bind_some_iff.mp res
  rw [Async.State.settle_pending (fresh s).1 r ok] at settled
  cases settled; cases last
  have facts := attach_ready (r := r) sub (s.jobs.alloc.put_here _ _)
    (Nat.lt_succ_self s.jobs.fresh)
  refine ⟨?_,facts.2.2⟩
  exact facts.1.trans (congrArg (· ++ [((k,d),r)]) (List.append_nil s.jobs.queue))

theorem later {strict reject expr s t} (ok : promise strict reject expr s = some t) :
    ∃ x h v d, eval strict s.world expr = some (x,h) ∧ encode x = some v ∧
      t.jobs.queue = s.jobs.queue ++
        [((.listener,d),if reject then .rejected v else .fulfilled v)] ∧
      t.calls = s.calls ∧ t.host = s.host := by
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨x,h⟩,result,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,encoded,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,res,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨d,w⟩,sub,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨x,h,v,d,result,encoded,fresh_then (s := {s with world := (h.allocate {prototype := some 39}).2}) (legalValue encoded reject) res sub⟩

theorem compared {strict a xs s t} (ok : execute strict a s (.array xs) = some t) :
    a = .record ∧ ∃ vs h, arguments strict xs s.world = some (vs,h) ∧
      AsyncSelf.Compared strict "rejectionValues" vs h t.world ∧ t.calls = s.calls := by
  obtain ⟨_,mode,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨vs,h⟩,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨w,op,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨gate.mp mode,vs,h,read,AsyncSelf.compared op,rfl⟩

theorem returned {strict a fn s t} (ok : execute strict a s (.invoke true fn) = some t) :
    fetch strict "undefined" s.world = some .undef ∧ invoke strict a s fn = some t := by
  obtain ⟨expected,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,call,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨p,normal,rest⟩ := Assign.bind_some_iff.mp rest
  cases normal
  obtain ⟨_,test,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  have eq : expected = .undef := (same_iff _ _).mp (gate.mp test)
  cases eq
  exact ⟨read,call⟩

end JsProof.Test262.AsyncSelfDone

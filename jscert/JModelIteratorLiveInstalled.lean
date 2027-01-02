import JModelIteratorLivePerform
import JModelIteratorTrialWrite

/-!
A successful assignment on these receivers stores an own data property. A setter cannot counterfeit the store since this dispatcher rejects its argument shape.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorReplacement
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data Response)
open GeneratorMeta (V key guarded)
open Iteration.Helper (Request)
open IteratorClosure (on closedKey)
open IteratorLive (Body Definition Table Setup Command Wanted)
open IteratorFrom (ObjectResult initial)
open IteratorObserved (Field Fields)
variable {i j fn : ObjectId} {h t : Memory} {result : Objects.Completion V}
  {b : Body} {self v : V} {args : List V} {q : Request} {fixed : Bool} {fs : Table}
  {s z : IteratorLive.State} {st : Setup} {a : Definition} {cmd : Command}
  {commands : List Command} {p : IteratorLive.Program} {out : Response} {want : Wanted}
variable {name : Key} {call : Calls Cell} {d : Option Descriptor}

theorem own_read {obj : Objects.Object} {e c : Bool} (node : h.node i = some obj)
    (own : obj.own name = some (.data v true e c)) :
    IteratorApply.Read call h i name v := by
  apply IteratorApply.read_iff.mpr
  have size := Heap.node_lt node
  cases eq : h.nodes.length with
  | zero => rw [eq] at size; exact False.elim (Nat.not_lt_zero _ size)
  | succ n => exact ⟨_,.own node own,.data⟩

theorem installed_data (wrote : WriteData h name v (.object i) (.normal true,t)) :
    IteratorApply.Read call t i name v := by
  cases wrote with
  | replace node _ =>
    exact own_read (Heap.node_setNode node _) (Objects.Object.own_put _ _ _)
  | create node _ _ =>
    exact own_read (e:=true) (c:=true) (Heap.node_setNode node _) (Objects.Object.own_put _ _ _)

theorem installed_write {out : Outcome Cell Bool}
    (wrote : Write IteratorTrace.call h name v (.object i) d out)
    (normal : out = (.normal true,t)) : IteratorApply.Read call t i name v := by
  cases wrote with
  | absent ran | data ran => rw [normal] at ran; exact installed_data ran
  | readonly | missing => cases normal
  | setter => rw [IteratorTrial.setter_stuck] at normal; cases normal

theorem installed (hit : Ends (IteratorObserved.put i name v) h () t) :
    IteratorApply.Read call t i name v := by
  obtain ⟨_,_,wrote⟩ := IteratorObserved.put_iff.mp hit
  exact installed_write wrote rfl

theorem replaced_read (set : Replace s q (some b) z) (call : Calls Cell) :
    IteratorApply.Read call z.heap z.receiver (IteratorFrom.property q) (.object s.heap.nodes.length) := by
  obtain ⟨v,u,made,wrote,who,_⟩ := set
  have value : .object s.heap.nodes.length = v := congrArg Prod.fst (prepare_iff.mp made)
  rw [← who,value]
  exact installed wrote

theorem retains {old : Body} (set : Replace s q (some b) z)
    (before : s.table.lookup fn = some old) (earlier : fn < s.heap.nodes.length) :
    z.table.lookup fn = some old := by
  have ne : (fn == s.heap.nodes.length) = false := decide_eq_false (Nat.ne_of_lt earlier)
  rw [(fresh_method set).1,List.lookup_cons,ne]
  exact before

end JsProof.JSCert.Registered.IteratorReplacement

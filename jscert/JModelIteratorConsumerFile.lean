import JModelIteratorConsumerOriginal

/-!
The original Pass still has a bidirectional projection. The same parser and accepted computation certify an additional trace with full heap allocation. Each class attempt in any suffix must use the allocated receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorConsumerVM
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorApply (Env)
open IteratorInputs (userNext)
open IteratorPlan (hidden iterProto)
open IteratorConsumer (Mode Receiver plain mapper)
open Keyed.Constructor (nextKey valueKey)
variable {fn : ObjectId} {cls : Option ObjectId} {v : V} {recv : Receiver}
theorem class_head {c : ObjectId} {s u : IteratorApply.Env} {a : IteratorConsumer.Attempt}
    {rest : List IteratorConsumer.Attempt}
    (ran : Ends (schedule (some c) (a::rest)) s () u) :
    ∃ v t, Ends (IteratorApply.demand a.input) s (.normal v) t ∧
      ∃ recv z, Constructed t.heap v c recv ∧
        Ends (consume (IteratorConsumer.context v recv (some c)) recv.id (some c))
          recv.heap .typeError z ∧ a.typeError = true ∧
        Ends (schedule (some c) rest) {t with heap := z} () u := by
  obtain ⟨mid,first,last⟩ := Flow.Series.cons.mp (relation.mp ran)
  obtain ⟨v,t,input,recv,z,made,used,ok,rfl⟩ := step_iff.mp (relation.mpr first)
  exact ⟨v,t,input,recv,z,built_class.mp made,used,ok,relation.mpr last⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String}
    {strict : Bool} :
    IteratorConsumer.Pass strict src ↔
      Accepted sys w IteratorConsumer.lexAll IteratorConsumer.parse strict src Original := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl original_iff.symm)

def Exact (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith IteratorConsumer.lexAll strict src ts ∧
    IteratorConsumer.parse ts = some p ∧ Checked p

theorem exact_pass {strict : Bool} {src : String} (ok : Exact strict src) :
    IteratorConsumer.Pass strict src := by
  obtain ⟨ts,p,lex,parse,ran⟩ := ok
  exact ⟨ts,p,lex,parse,original_iff.mp (conservative ran)⟩

theorem replay {src header body : String} {ts : Test262.Runtime.Tokens}
    {p : IteratorConsumer.Program} (joined : src = header ++ body)
    (comment : headerOK header = true) (lex : IteratorConsumer.lexAll body = .ok ts)
    (parsed : IteratorConsumer.parse ts = some p)
    (accepted : IteratorConsumer.check p = true) (strict : Bool) :
    Exact strict (script strict src) :=
  ⟨ts,p,lexedWith IteratorConsumer.lexAll joined comment lex strict,parsed,check_iff.mpr accepted⟩

end JsProof.JSCert.Registered.IteratorConsumerVM

import JSourcePipelineHistoryFlow

/-!
An adaptive client may select further calls and arguments after each
response. Equality compares the entire transcript and every initial
object and environment entry. Two singleton clients still suffice.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipeline
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
variable {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {client : Client} {fns : List Pipe.Ref} {ys zs : List Flow.Val}
  {q : Query} {more : Flow.Val → Client} {root : T}

def SameClients (cfg : Input) (left right : List String) :=
  ∀ st, Pipe.Basis st.val → ∀ client, Valid st.val client →
    ∃ (a b : St) (ys : List Flow.Val), Visible st.val a.val b.val ∧
      ∀ caller t zs, (Play cfg caller st left client t zs ↔ t = a ∧ zs = ys) ∧
        (Play cfg caller st right client t zs ↔ t = b ∧ zs = ys)

theorem SameClients.accepted (h : SameClients cfg left right) :
    ∃ ps qs, Pipe.parse left = some ps ∧ Pipe.parse right = some qs := by
  obtain ⟨a,b,ys,_,actual⟩ := h F.state_initial_0 Pipe.basis .stop trivial
  obtain ⟨ps,_,_,l,_⟩ := (actual Binding.caller a ys).1.mpr ⟨rfl,rfl⟩
  obtain ⟨qs,_,_,r,_⟩ := (actual Binding.caller b ys).2.mpr ⟨rfl,rfl⟩
  exact ⟨ps,qs,l,r⟩

theorem SameClients.cross {caller' : Ctx} (h : SameClients cfg left right) (basis : Pipe.Basis st.val)
    (ok : Valid st.val client) (l : Play cfg caller st left client after ys)
    (r : Play cfg caller' st right client other zs) :
    ys = zs ∧ Visible st.val after.val other.val := by
  obtain ⟨a,b,v,view,actual⟩ := h _ basis _ ok
  obtain ⟨rfl,rfl⟩ := (actual _ _ _).1.mp l
  obtain ⟨rfl,rfl⟩ := (actual _ _ _).2.mp r
  exact ⟨rfl,view⟩

theorem Same.clients (h : Same cfg left right) : SameClients cfg left right := by
  obtain ⟨ps,qs,l,r⟩ := h.accepted
  have equal := (same_iff _ l r).mp h
  intro st basis client input
  obtain ⟨n,alloc⟩ := basis.state.allocation
  obtain ⟨_,a,first⟩ := start cfg basis input alloc ps
  obtain ⟨_,b,second⟩ := start cfg basis input alloc qs
  refine ⟨a,b,replies ps client,visible first.prior second.prior,fun caller t zs =>
    ⟨first.iff l caller t zs,?_⟩⟩
  rw [second.iff r,same_replies equal]

theorem adaptive_iff (cfg : Input) (left right : List String) :
    compare left right = some .equivalent ↔ SameClients cfg left right := by
  constructor
  · exact fun yes => ((equivalent_iff cfg left right).mp yes).clients
  · intro same
    obtain ⟨ps,qs,l,r⟩ := same.accepted
    apply (clients_iff l r).mpr
    intro client input
    obtain ⟨_,alloc⟩ := Pipe.basis.state.allocation
    obtain ⟨_,_,first⟩ := start cfg Pipe.basis input alloc ps
    obtain ⟨_,_,second⟩ := start cfg Pipe.basis input alloc qs
    exact (same.cross Pipe.basis input ((first.iff l Binding.caller _ _).mpr ⟨rfl,rfl⟩)
      ((second.iff r Binding.caller _ _).mpr ⟨rfl,rfl⟩)).1

theorem adaptive_flow_iff (l : Pipe.parse left = some ps) (r : Pipe.parse right = some qs) :
    compare left right = some .equivalent ↔ ∀ checked client s t out,
      Flow.Runs (machine ps checked) (interact ps client) s out t ↔
      Flow.Runs (machine qs checked) (interact qs client) s out t := by
  constructor
  · intro h checked client s t out
    have eq := (flow_iff ps qs).mp ((equivalent_flow l r).mp h)
    rw [client_iff,client_iff,same_replies eq]
  · intro h
    apply (clients_iff l r).mpr
    intro client _
    let s := Flow.Module.initial (Pipe.functions 0 ps)
    have observed := (h false client s s _).mp (run_client ps false client s)
    exact Except.ok.inj ((client_iff _ _ _ _ _ _).mp observed).1

end JsProof.JSCert.Source.Pipeline

#print axioms JsProof.JSCert.Source.Pipeline.SameClients.accepted
#print axioms JsProof.JSCert.Source.Pipeline.SameClients.cross
#print axioms JsProof.JSCert.Source.Pipeline.Same.clients
#print axioms JsProof.JSCert.Source.Pipeline.adaptive_iff
#print axioms JsProof.JSCert.Source.Pipeline.adaptive_flow_iff

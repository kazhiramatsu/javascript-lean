import JSourcePipelineMachine

/-!
A client is a well-founded tree of calls. Each next request can depend on
the previous result. Receiver and argument identities come from the
initial heap, so a client cannot guess a private allocation address.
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

structure Query where
  caller : Ctx
  receiver : E .t_value
  subject : Flow.Val
  agrees : receiver.val = .val subject
  arg : Flow.Val

inductive Client where
  | stop
  | ask (q : Query) (more : Flow.Val → Client)

variable {client : Client} {fns : List Pipe.Ref} {ys zs : List Flow.Val}
  {q : Query} {more : Flow.Val → Client} {root : T}

def Valid (root : T) : Client → Prop
  | .stop => True
  | .ask q more =>
    Invariant.Value root q.receiver.val ∧ Invariant.Value root (.val q.arg) ∧
    ∀ y, Invariant.Value root (.val y) → Valid root (more y)

def replies (ps : List Package) : Client → List Flow.Val
  | .stop => []
  | .ask q more =>
    let y := Pipe.apply ps q.arg
    y :: replies ps (more y)

theorem result_live (ps : List Package) (ok : Invariant.Value root (.val x)) :
    Invariant.Value root (.val (Pipe.apply ps x)) := by
  rw [normal]
  cases form ps with
  | keep => exact ok
  | constant b => exact .primitive (.boolean b)
  | clear =>
    change Invariant.Value root (.val (if Flow.truth x then Flow.flag false else x))
    split
    · exact .primitive (.boolean false)
    · exact ok

theorem replies_live (ps : List Package) (valid : Valid root client) :
    ∀ y ∈ replies ps client, Invariant.Value root (.val y) := by
  induction client with
  | stop => intro y h; cases h
  | ask q more ih =>
    obtain ⟨_,arg,ready⟩ := valid
    have live := result_live ps arg
    intro y mem
    rcases List.mem_cons.mp mem with eq|tail
    · exact eq.symm ▸ live
    · exact ih _ (ready _ live) y tail

theorem same_replies (eq : form ps = form qs) (client : Client) :
    replies ps client = replies qs client := by
  induction client with
  | stop => rfl
  | ask q more ih =>
    simp only [replies,(form_iff _ _).mp eq,ih]

def request (caller : Ctx) (x : Flow.Val) : Query :=
  ⟨caller,Pipe.receiver,.undef,Catch.undefined_value,x⟩

def once (caller : Ctx) (x : Flow.Val) :=
  Client.ask (request caller x) fun _ => .stop

theorem valid_once (caller : Ctx) (ok : Invariant.Value root (.val x)) :
    Valid root (once caller x) := by
  refine ⟨?_,ok,fun _ _ => trivial⟩
  change Invariant.Value root Pipe.receiver.val
  rw [Pipe.receiver,Catch.undefined_value]
  exact .primitive .undef

theorem clients_iff (l : Pipe.parse left = some ps) (r : Pipe.parse right = some qs) :
    compare left right = some .equivalent ↔
      ∀ client, Valid F.state_initial_0.val client → replies ps client = replies qs client := by
  rw [equivalent_flow l r,flow_iff]
  constructor
  · exact fun eq client _ => same_replies eq client
  · intro h
    apply Decidable.byContradiction
    intro diff
    have eq := h _ (valid_once Binding.caller (initial (probe_cases ps qs)).value)
    exact separates diff (List.cons.inj eq).1

end JsProof.JSCert.Source.Pipeline

#print axioms JsProof.JSCert.Source.Pipeline.result_live
#print axioms JsProof.JSCert.Source.Pipeline.replies_live
#print axioms JsProof.JSCert.Source.Pipeline.same_replies
#print axioms JsProof.JSCert.Source.Pipeline.valid_once
#print axioms JsProof.JSCert.Source.Pipeline.clients_iff

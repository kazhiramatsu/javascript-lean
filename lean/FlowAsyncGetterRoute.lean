import FlowAsyncGetterInspect

/-!
Custom continuations are distinguished by an exact capability token
and a private tag. Assimilation and forwarding run on the native path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGetterComposition
open AsyncGeneratorGetter
open PromiseMethod (World Job)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def route (p : Script) (c : Client) (id : Nat) (r : Async.Outcome) : Code Context Packet :=
  match p.position,id,r with
  | .unopened,2,out => inspectReject p c 2 false out
  | .completed _,2,.fulfilled (.scalar .undef) =>
    .done (completedRequest {c with marked := true} 2 .undef true)
  | .completed first,3,out => checkFirst c first p.source.message out
  | .completed _,5,out => inspectReject p c 5 true out
  | .yielding ..,1,.fulfilled (.scalar v) => .done (completedRequest c 1 v false)
  | .yielding _ v _,3,out => caught c p.source.message v out
  | .yielding ..,6,.fulfilled (.scalar v) => .done (completedRequest c 6 v true)
  | .yielding _ _ expected,4,out => inspectCatch p c expected out
  | _,_,_ => .blocked "unexpected generator continuation"

theorem route_eq (p c id r s) :
    effect (route p c id r) s = (dispatch p c id r).map (fun out => (out,s)) := by
  unfold route dispatch
  cases p.position <;> rcases id with _|(_|(_|(_|(_|(_|(_|k))))))
  all_goals
    first
    | rfl
    | exact rejectCheck_eq _ _ _ _ _ _
    | exact first_eq _ _ _ _ _
    | exact caught_eq _ _ _ _ _
    | exact catch_eq _ _ _ _ _
    | skip
  all_goals cases r with
    | rejected => rfl
    | fulfilled v =>
      cases v with
      | scalar x => cases x <;> rfl
      | _ => rfl

def reply (p : Script) (c : Client) : Job → Code Context Packet
  | (.reaction cap (.thenPair .absent .absent),r) =>
    fetch (guard (cap.token = cap.dest)) fun _ => route p c cap.dest r
  | j => .done (c,[.native j])

theorem reply_eq (p c j s) :
    effect (reply p c j) s = (decode p c j).map (fun out => (out,s)) := by
  obtain ⟨tag,r⟩ := j
  cases tag with
  | reaction cap link =>
    cases link with
    | cleanup => rfl
    | thenPair a b =>
      cases a <;> cases b <;> try rfl
      rw [reply,decode]
      cases (guard (cap.token = cap.dest) : Option Unit) with
      | none => rfl
      | some => exact route_eq _ _ _ _ _
  | _ => rfl

theorem install_eq (pkt : Packet) (s : Context) :
    effect (install pkt) s = (enact s.world pkt).map (Prod.mk ()) := by
  rw [install,effect,Flow.Linear.sequence,Flow.Linear.isolate_eq,sequence_eq,enact]
  cases execute s.world pkt.2 <;> rfl

def next (p : Script) (j : Job) : Code Context Unit :=
  .read fun s => (reply p s.client j).bind install

theorem next_eq (p j s) : effect (next p j) s = (handle p s j).map (Prod.mk ()) := by
  rw [next,effect,Flow.Linear.sequence,reply_eq,handle]
  cases decode p s.client j with
  | none => rfl
  | some pkt => exact install_eq pkt s

end JsProof.Test262.AsyncGetterComposition

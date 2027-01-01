import FlowAsyncBrandLaunch
import Test262AsyncGeneratorBrandRules

/-!
A handler checks the identity of the rejection before inspecting the
prototype chain. Collection stores the original index. Only fulfillment of
the last outstanding element can fulfill the aggregate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncBrandComposition
open AsyncGeneratorBrand
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

abbrev Packet := Actor × Ops

def checkError (i : Nat) (ctor : Target) : Async.Outcome → Code World Async.Outcome
  | .fulfilled _ => .done (fail i)
  | .rejected (.object id) =>
    fetch (guard (id = i)) fun _ => .read fun _ =>
      fetch ctor.matches fun ok => .done (if ok then Async.unitResult else fail i)
  | _ => .blocked "rejection is not an exception object"

theorem checkError_eq (i ctor r w) :
    effect (checkError i ctor r) w = (inspect i ctor r).map (fun out => (out,w)) := by
  cases r with
  | fulfilled => rfl
  | rejected e =>
    cases e with
    | object id =>
      rw [checkError,inspect,instance_test]
      cases (guard (id = i) : Option Unit) <;> rfl
    | scalar | testError | promise => rfl

theorem inspection {i ctor r w out u} :
    Runs machine (checkError i ctor r) w out u ↔ Inspection i ctor r out ∧ w = u := by
  rw [Flow.Linear.runs_iff,checkError_eq,← inspection_iff]
  cases inspect i ctor r with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some => rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

def element (n i : Nat) (s : Actor) : Async.Outcome → Code World Packet
  | .rejected e =>
    .done (s,[.settle (group n) (.rejected e),.settle (hidden n i) Async.unitResult])
  | .fulfilled v =>
    .read fun _ => match s.remaining with
    | 0 => .blocked "duplicate collection"
    | count+1 =>
      let next := {s with remaining := count,values := s.values ++ [(i,v)]}
      let response := AsyncEdge.Op.settle (hidden n i) Async.unitResult
      if count = 0 then .done (next,[.settle (group n) (array n),response])
      else .done (next,[response])

theorem element_eq (n i s r w) :
    effect (element n i s r) w = (receive n i s r).map (fun out => (out,w)) := by
  cases r with
  | rejected => rfl
  | fulfilled =>
    rw [element,effect,receive]
    cases s.remaining with
    | zero => rfl
    | succ k => cases k <;> rfl

def route (n : Nat) (s : Actor) : Job → Code World Packet
  | (.inspect i x,r) =>
    (checkError i x r).bind fun out => .done (s,[.settle (child i) out])
  | (.collect i,r) => element n i s r
  | (.pass,r) => .done (s,[.settle (passed n) (answer r)])
  | (.done,r) => .done ({s with reports := s.reports ++ [value r]},
      [.settle (terminal n) Async.unitResult])

theorem route_eq (n s j w) :
    effect (route n s j) w = (react n s j).map (fun out => (out,w)) := by
  obtain ⟨tag,r⟩ := j
  cases tag with
  | inspect i ctor =>
    rw [route,Flow.Linear.sequence,checkError_eq,react]
    cases inspect i ctor r <;> rfl
  | collect => exact element_eq _ _ _ _ _
  | pass | done => rfl

def record (p : Client) (s : Log) (j : Job) : Code World (Log × Ops) :=
  (route p.calls.length s.actor j).bind fun (next,ops) =>
    .done (⟨next,s.jobs ++ [j]⟩,ops)

theorem record_eq (p : Client) (k s j w) :
    effect (record p s j) w = (p.advance k s j).map (fun out => (out,w)) := by
  rw [record,Flow.Linear.sequence,route_eq,AsyncGeneratorBrand.Program.advance]
  rcases react p.calls.length s.actor j with _|⟨_,_⟩ <;> rfl

def implementation (p : Client) : AsyncEdgeComposition.Implementation p.driver where
  start := start p
  next j := .read fun w => AsyncEdgeComposition.install (record p w.data j)
  launch _ t := start_iff _ _ _
  react j s t := by
    rw [effect,AsyncEdgeComposition.install_eq (record_eq p s.tasks.fresh _ _ _)]
    exact AsyncEdgeComposition.send_iff (change := p.advance s.tasks.fresh s.data j) (s := s)

end JsProof.Test262.AsyncBrandComposition

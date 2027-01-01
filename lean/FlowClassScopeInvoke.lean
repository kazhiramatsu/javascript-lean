import FlowClassScopeResolve

/-!
Look up the public property before evaluating arguments. A fresh receiver
is allocated after argument evaluation and before the closure executes.
The lexical environment is retrieved with the public function identity.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ScopeFlow
open Values Objects PrivateScope
open Flow (Runs)
open ClassFlow (ProgramStep)
open Flow.Effect (Implements)

variable {fs : Functions} {h t : Store}
  {args : List Argument} {values : List Objects.Value} {c : Call}
  {s : State} {base : ObjectId} {key : Key} {out : Reply}

def arguments : List Argument → ProgramStep (List Objects.Value)
  | [] => .done []
  | arg::rest =>
    ClassFlow.fetch (fun h => arg.eval h) fun v =>
    (arguments rest).bind fun vs => .done (v::vs)

theorem arguments_iff :
    Runs (slots fs) (arguments args) h values t ↔ actuals h args = some values ∧ h = t := by
  induction args generalizing values with
  | nil => rw [arguments,actuals,Runs.done_iff,Option.some.injEq]
  | cons arg args ih =>
    rw [arguments,ClassFlow.fetch,Runs.read_iff,ClassFlow.choose_iff,actuals]
    constructor
    · rintro ⟨v,one,rest⟩
      obtain ⟨vs,u,tail,done⟩ := Runs.bind_iff.mp rest
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
      obtain ⟨ok,rfl⟩ := ih.mp tail
      rw [one,ok]
      exact ⟨rfl,rfl⟩
    · rintro ⟨all,same⟩
      obtain ⟨v,one,rest⟩ := splitBind all
      obtain ⟨vs,ok,done⟩ := splitBind rest
      cases done
      exact ⟨_,one,Runs.bind_iff.mpr ⟨_,_,ih.mpr ⟨ok,same⟩,.done⟩⟩

def dispatch (s : State) (c : Call) (base : ObjectId)
    (found : Option Found) (vs : List Objects.Value) : ProgramStep Reply :=
  match found with
  | none =>
    if c.receiver = .same then .done (.error .noPublicMethod)
    else .blocked "cannot rebind missing method"
  | some prop =>
    ClassFlow.choose (methodId prop.descriptor) fun i =>
    ClassFlow.choose (lookup i s.gates) fun fn =>
    (.action (fun h => c.receiver.eval h base) "receiver unavailable" : ProgramStep _).bind
      fun receiver => closure fn receiver vs

def select (s : State) (c : Call) (base : ObjectId) (key : Key) : ProgramStep Reply :=
  ClassFlow.fetch (fun h => search h base key h.nodes.length) fun found =>
  (arguments c.args).bind (dispatch s c base found)

theorem select_iff :
    Runs (slots s.functions) (select s c base key) s.heap out t ↔
      ∃ vs, actuals s.heap c.args = some vs ∧ Dispatch c s base key vs out t := by
  rw [select,ClassFlow.fetch,Runs.read_iff,ClassFlow.choose_iff]
  constructor
  · rintro ⟨found,hit,run⟩
    obtain ⟨vs,u,computed,rest⟩ := Runs.bind_iff.mp run
    obtain ⟨args,same⟩ := arguments_iff.mp computed
    subst u
    refine ⟨vs,args,?_⟩
    cases found with
    | none =>
      rw [dispatch] at rest
      split at rest
      · rename_i receiver
        obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp rest
        exact .absent (search_iff.mpr hit) receiver
      · cases rest
    | some prop =>
      rw [dispatch] at rest
      obtain ⟨fid,method,cont⟩ := ClassFlow.choose_iff.mp rest
      obtain ⟨fn,gate,code⟩ := ClassFlow.choose_iff.mp cont
      obtain ⟨receiver,before,created,tail⟩ := Runs.bind_iff.mp code
      exact .applied (search_iff.mpr hit) method gate (Runs.action_iff.mp created)
        (closure_iff.mp tail)
  · rintro ⟨vs,args,chosen⟩
    cases chosen with
    | absent path receiver =>
      refine ⟨_,search_iff.mp path,Runs.bind_iff.mpr
        ⟨vs,s.heap,arguments_iff.mpr ⟨args,rfl⟩,?_⟩⟩
      rw [dispatch,ite_eq_left receiver]
      exact .done
    | applied path method gate receiver ran =>
      refine ⟨_,search_iff.mp path,Runs.bind_iff.mpr
        ⟨vs,s.heap,arguments_iff.mpr ⟨args,rfl⟩,?_⟩⟩
      rw [dispatch]
      exact ClassFlow.choose_iff.mpr ⟨_,method,ClassFlow.choose_iff.mpr
        ⟨_,gate,Runs.bind_iff.mpr ⟨_,_,Runs.action_iff.mpr receiver,closure_iff.mpr ran⟩⟩⟩

def invoke (s : State) (c : Call) : ProgramStep Reply :=
  ClassFlow.fetch c.source.eval fun base =>
  ClassFlow.choose (nameKey c.method) (select s c base)

theorem invoke_iff :
    Runs (slots s.functions) (invoke s c) s.heap out t ↔ Invoked c s out t := by
  rw [invoke,ClassFlow.fetch,Runs.read_iff,ClassFlow.choose_iff]
  constructor
  · rintro ⟨base,path,run⟩
    obtain ⟨key,converted,tail⟩ := ClassFlow.choose_iff.mp run
    obtain ⟨vs,args,done⟩ := select_iff.mp tail
    exact ⟨base,key,vs,path,converted,args,done⟩
  · rintro ⟨base,key,vs,path,converted,args,done⟩
    exact ⟨base,path,ClassFlow.choose_iff.mpr ⟨key,converted,select_iff.mpr ⟨vs,args,done⟩⟩⟩

end JsProof.Test262.Classes.ScopeFlow

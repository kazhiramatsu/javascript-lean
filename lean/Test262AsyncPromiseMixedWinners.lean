import Test262AsyncPromiseMixedPost

/-!
The winning arrival, its exact slot settlement and the complete preceding list of failures are recovered from a successful execution. The rejection observer separately constrains the string concatenation in input order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open AsyncPromiseOrder (Rows first expected)
open Async (Outcome)

inductive OnlyRejected : Rows → Prop where
  | nil : OnlyRejected []
  | cons {xs : Rows} {i v} : OnlyRejected xs → OnlyRejected ((i,.rejected v)::xs)

theorem first_fulfillment {xs : Rows} {r : Outcome} (found : first xs (some false) = some r) :
    ∃ earlier i later v, xs = earlier ++ (i,r)::later ∧ OnlyRejected earlier ∧ r = .fulfilled v := by
  induction xs with
  | nil => cases found
  | cons row xs ih =>
    obtain ⟨i,value⟩ := row
    cases value with
    | fulfilled v =>
      change some (Outcome.fulfilled v) = some r at found
      cases found
      exact ⟨[],i,xs,v,rfl,.nil,rfl⟩
    | rejected v =>
      obtain ⟨earlier,k,later,answer,eq,failed,won⟩ := ih found
      exact ⟨(i,.rejected v)::earlier,k,later,answer,by rw [eq]; rfl,.cons failed,won⟩

theorem no_fulfillment {xs : Rows} (missing : first xs (some false) = none) :
    OnlyRejected xs := by
  induction xs with
  | nil => exact .nil
  | cons row xs ih =>
    obtain ⟨i,value⟩ := row
    cases value with
    | fulfilled => cases missing
    | rejected => exact .cons (ih missing)

variable {f : File} {last : Snapshot}

theorem File.Execution.method (ok : f.Execution last) : last.context.group.op = f.op := by
  obtain ⟨_,_,started,_⟩ := ok
  exact (launch_ok started).op

theorem File.Success.race (ok : f.Success last) (method : f.op = .race)
    {x : Atom} (probe : f.watch = .same x) :
    ∃ i later, last.state.rows last.context.group = (i,.fulfilled (.scalar x.value))::later ∧
      last.state.world.tasks.lookup last.context.group.cap.dest =
        some (.settled (.fulfilled (.scalar x.value))) := by
  obtain ⟨r,slot,result,sat,_⟩ := ok.post.result.result
  unfold Satisfies at sat
  rw [probe] at sat
  change r = .fulfilled (.scalar x.value) at sat
  subst r
  rw [expected,ok.1.method,method] at result
  cases rows : last.state.rows last.context.group with
  | nil => rw [rows] at result; cases result
  | cons row later =>
    obtain ⟨i,v⟩ := row
    rw [rows] at result
    have eq : v = .fulfilled (.scalar x.value) := Option.some.inj result
    exact ⟨i,later,by rw [eq],slot⟩

theorem File.Success.anyWinner (ok : f.Success last) (method : f.op = .any)
    {x : Atom} (probe : f.watch = .same x) :
    ∃ earlier i later, last.state.rows last.context.group =
        earlier ++ (i,.fulfilled (.scalar x.value))::later ∧ OnlyRejected earlier ∧
      last.state.world.tasks.lookup last.context.group.cap.dest =
        some (.settled (.fulfilled (.scalar x.value))) := by
  obtain ⟨r,slot,result,sat,_⟩ := ok.post.result.result
  unfold Satisfies at sat
  rw [probe] at sat
  change r = .fulfilled (.scalar x.value) at sat
  subst r
  rw [expected,ok.1.method,method] at result
  cases winner : first (last.state.rows last.context.group) (some false) with
  | none =>
    rw [winner] at result
    cases size : ((last.state.rows last.context.group).length == last.context.group.count) <;>
      rw [size] at result <;> cases result
  | some r =>
    rw [winner] at result
    have eq : r = .fulfilled (.scalar x.value) := Option.some.inj result
    subst r
    obtain ⟨prior,i,more,_,eq,rejected,_⟩ := first_fulfillment winner
    exact ⟨prior,i,more,eq,rejected,slot⟩

theorem File.Success.anyRejected (ok : f.Success last)
    {unexpected text} (probe : f.watch = .joined unexpected text) :
    OnlyRejected (last.state.rows last.context.group) ∧
    Joined (last.state.rows last.context.group) 0 f.values.length text ∧
    last.state.world.tasks.lookup last.context.group.cap.dest =
      some (.settled (.rejected last.context.group.value)) := by
  obtain ⟨r,slot,result,sat,_⟩ := ok.post.result.result
  unfold Satisfies at sat
  rw [probe] at sat
  obtain ⟨op,answer,count,joined⟩ := sat
  subst r
  rw [expected,op] at result
  cases winner : first (last.state.rows last.context.group) (some false) with
  | none => exact ⟨no_fulfillment winner,by rw [← count]; exact joined,slot⟩
  | some candidate =>
    rw [winner] at result
    have eq : candidate = .rejected last.context.group.value := Option.some.inj result
    subst candidate
    obtain ⟨_,_,_,_,_,_,impossible⟩ := first_fulfillment winner
    cases impossible

end JsProof.Test262.AsyncPromiseMixed

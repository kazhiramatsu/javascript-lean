import Test262AsyncPrivateCallJobs

/-!
Connect class setup to the actual initial queue, including both constructor requests despite reassignment, and characterize every scheduled step as an execution of the head job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPrivateCall
open Values (Text Datum Number)
open Classes.DecimalKeys (splitBind)
open Classes.Elements (lineEnd block)
open Objects (Key ObjectId)
open Classes (Address Store findSlot lookup install)
open Classes.PrivateGenerator (Table dispatch)

def launch (p : Program) : Option Ledger := do
  if p.form.methodBody then
    let (_,s) ← issue p .first {}
    let (id,t) ← issue p .second s
    chain t id
  else
    let (id,t) ← issue p .field {}
    finish t id

theorem constructor_issued {p who w s ctx a t}
    (ok : constructor p who w s = some (ctx,a,t)) :
    create w = some (ctx.c,ctx.world) ∧ constructorChecks ctx.world ctx.c = some ctx.fn ∧
    named ctx.world ctx.fn = true ∧ issue p who s = some (a,t) := by
  obtain ⟨⟨_,_⟩,made,ok⟩ := splitBind ok
  obtain ⟨f,inspected,ok⟩ := splitBind ok
  obtain ⟨_,before,ok⟩ := splitBind ok
  obtain ⟨⟨_,_⟩,issued,ok⟩ := splitBind ok
  obtain ⟨_,after,ok⟩ := splitBind ok
  cases ok
  refine ⟨made,inspected,?_,issued⟩
  cases gen : p.form.generatorBody with
  | true => rw [gen] at after; exact guardTrue after
  | false => rw [gen] at before; exact guardTrue before

theorem initial {p ctx s} (ok : enter p = some (ctx,s)) : launch p = some s := by
  obtain ⟨w,_,issued⟩ := entered ok
  unfold Issued at issued
  rw [launch]
  split at issued
  next method =>
    obtain ⟨first,a,u,second,b,t,one,two,_,_,_,_,_,_,chained⟩ := issued
    rw [ite_eq_left method,(constructor_issued one).2.2.2]
    dsimp only [Bind.bind,Option.bind]
    rw [(constructor_issued two).2.2.2]
    exact chained
  next field =>
    obtain ⟨_,_,a,t,issue,finish⟩ := issued
    rw [ite_eq_right field,issue]
    exact finish

def pending (s : Ledger) := s.queue.map (fun item => item.1.stage)

/-- The projected queue after Script execution includes *both*
constructors. No promise reaction has run during the synchronous script. -/
theorem retained {p ctx s} (ok : enter p = some (ctx,s)) :
    pending s = match p.form with
      | .method => [.compare .first,.compare .second]
      | .generator => [.unwrap .first,.unwrap .second]
      | _ => [.compare .field] := by
  have h := initial ok
  obtain ⟨form,expr,d,e,r⟩ := p
  cases form <;> cases h <;> rfl

def drain (p : Program) (ctx : Context) (q : Queue) : List Stage → Option Queue
  | [] => some q
  | phase::rest => do drain p ctx (← step p ctx q phase) rest

inductive Runs (p : Program) (ctx : Context) : Queue → List Stage → Queue → Prop
  | stop : Runs p ctx q [] q
  | next {q : Queue} {task : Task} {r : Async.Outcome} {rest next stages final} :
    q.ledger.queue = (task,r)::rest →
    execute p ctx (pop q rest) task r = some next →
    Runs p ctx next stages final → Runs p ctx q (task.stage::stages) final

theorem drain_iff {p ctx q phases final} :
    drain p ctx q phases = some final ↔ Runs p ctx q phases final := by
  constructor
  · intro ok
    induction phases generalizing q with
    | nil => cases ok;exact .stop
    | cons phase rest ih =>
      rw [drain] at ok
      obtain ⟨n,ran,tail⟩ := splitBind ok
      obtain ⟨task,r,queue,eq,stage,next⟩ := step_iff.mp ran
      rw [← stage]
      exact .next eq next (ih tail)
  · intro run
    induction run with
    | stop => rfl
    | @next q task r rest next stages final hit out _ ih =>
      rw [drain,step_iff.mpr ⟨task,r,rest,hit,rfl,out⟩]
      exact ih

theorem Runs.deterministic {p ctx q stages first second}
    (a : Runs p ctx q stages first) (b : Runs p ctx q stages second) : first = second :=
  Option.some.inj ((drain_iff.mpr a).symm.trans (drain_iff.mpr b))

end JsProof.Test262.AsyncPrivateCall

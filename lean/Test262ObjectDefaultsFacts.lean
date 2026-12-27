import Test262ObjectDefaults

/-!
Consequences for actual argument identity, prior object allocations,
parameter initialization failures and delayed generator execution.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ObjectDefaults
open Values
open Defaults (Item Input Initializer Formal Callee Call Action Post Globals
  Env Status Expected Event Bound Chosen Ran Delivered Launch Completes
  Started Checked splitBind actuals lookup)

theorem visible {name e} (live : Keeps name e)
    (unshadowed : Defaults.lookup name e.locals = none) :
    e.read name = some (.value holder) := by
  unfold Keeps at live
  rw [Env.read,Env.cell,unshadowed,live]
  rfl

theorem Executed.argument {p : Program} {events} (ok : Executed p events)
    {before after : List Defaults.Input}
    (position : p.call.args = before ++ .localRef p.owner :: after) :
    ∃ args first tail : List Item,
      actuals p.installed p.call.args = some args ∧ first.length = before.length ∧
      args = first ++ holder :: tail := by
  obtain ⟨_,_,_,_,start,_⟩ := ok
  obtain ⟨args,_,_,given,_⟩ := start
  change actuals p.installed p.call.args = some args at given
  refine ⟨args,?_⟩
  rw [position] at given
  obtain ⟨first,tail,size,order⟩ := supplied_holder p given
  rw [position]
  exact ⟨first,tail,given,size,order⟩

theorem Executed.early {p : Program} {events why} (ok : Executed p events)
    (caught : p.call.catches = some why) :
    ∃ args before f rest init e post, actuals p.installed p.call.args = some args ∧
      p.params = before ++ f :: rest ∧
      Bound (Env.enter p.installed p.params) before args (.value ()) e ∧
      Defaults.supplied (args.drop before.length) = .undef ∧ f.init = some init ∧
      Defaults.RaisedBy e why init ∧ Keeps p.owner e ∧
      Checked p.core e.globals p.post post ∧ events = .caught why :: post := by
  obtain ⟨args,before,f,rest,init,e,post,values,params,bound,missing,selected,cause,
    checked,order⟩ := ok.completed.early caught
  exact ⟨args,before,f,rest,init,e,post,values,params,bound,missing,selected,cause,
    preserved_formals bound (installed_here p),checked,order⟩

theorem Executed.paused {p : Program} {events} (ok : Executed p events)
    (gen : p.generator = true) (direct : p.call.catches = none)
    (paused : p.call.resume = false) :
    ∃ args e, actuals p.installed p.call.args = some args ∧
      Bound (Env.enter p.installed p.params) p.params args (.value ()) e ∧
      Keeps p.owner e ∧ Checked p.core e.globals p.post events := by
  obtain ⟨args,e,actual,bound,post⟩ := ok.completed.paused ((deferred p).trans gen) direct paused
  exact ⟨args,e,actual,bound,preserved_formals bound (installed_here p),post⟩

theorem Executed.resumed {p : Program} {events} (ok : Executed p events)
    (resume : p.call.resume = true) (direct : p.call.catches = none) :
    p.generator = true ∧
      ∃ args e first final post, actuals p.installed p.call.args = some args ∧
        Bound (Env.enter p.installed p.params) p.params args (.value ()) e ∧
        Keeps p.owner e ∧ Ran e p.body first final ∧ Keeps p.owner final ∧
        Checked p.core final.globals p.post post ∧ events = first ++ post := by
  obtain ⟨gen,args,e,first,final,post,actual,bound,body,checked,order⟩ :=
    ok.completed.resumed resume direct
  have live := preserved_formals bound (name := p.owner) (installed_here p)
  exact ⟨(deferred p).symm.trans gen,args,e,first,final,post,actual,bound,live,body,
    preserved_body body live,checked,order⟩
end JsProof.Test262.ObjectDefaults

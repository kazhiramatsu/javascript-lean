import Test262DefaultsParse
import Test262DefaultsCall

/-!
The effective Script is bound to a complete scan, a single declaration
and invocation, and a derivation covering all body and post-call
observations in order. A failed initializer is witnessed by an exact
parameter position, an undefined or omitted argument and a cause.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Defaults
open Values
open JsProof.Test262.Runtime (Lexeme)

def Program.run (p : Program) : Option (List Event) := do
  let launch ← p.start
  let (observations,globals) ← finish p launch
  let post ← checkAll p globals p.post
  return observations ++ post

def Program.check (p : Program) : Bool := p.run.isSome

def Completes (p : Program) (events : List Event) : Prop :=
  ∃ launch before globals after, Started p launch ∧ Delivered p launch before globals ∧
    Checked p globals p.post after ∧ events = before ++ after

theorem completed {p : Program} {events} (ok : p.run = some events) : Completes p events := by
  rw [Program.run] at ok
  obtain ⟨launch,start,ok⟩ := splitBind ok
  obtain ⟨⟨before,globals⟩,call,ok⟩ := splitBind ok
  obtain ⟨after,checked,ok⟩ := splitBind ok
  cases ok
  exact ⟨launch,before,globals,after,started start,delivered call,verified_all checked,rfl⟩

theorem Completes.early {p events why}
    (ok : Completes p events) (caught : p.call.catches = some why) :
    ∃ args before f rest init e post, actuals p.setup p.call.args = some args ∧
      p.params = before ++ f :: rest ∧
      Bound (Env.enter p.setup p.params) before args (.value ()) e ∧
      supplied (args.drop before.length) = .undef ∧ f.init = some init ∧
      RaisedBy e why init ∧ Checked p e.globals p.post post ∧
      events = .caught why :: post := by
  obtain ⟨l,first,globals,after,start,call,checks,order⟩ := ok
  obtain ⟨e,launched,trace,state⟩ := call.early caught
  cases launched
  cases trace
  cases state
  obtain ⟨args,actual,stopped⟩ := start.failed
  obtain ⟨before,f,rest,init,split,prior,missing,selected,cause⟩ := stopped.failure_at
  exact ⟨args,before,f,rest,init,e,after,actual,split,prior,missing,selected,cause,checks,order⟩

theorem Completes.paused {p events} (ok : Completes p events)
    (gen : p.callee.site.deferred = true) (direct : p.call.catches = none)
    (stopped : p.call.resume = false) :
    ∃ args e, actuals p.setup p.call.args = some args ∧
      Bound (Env.enter p.setup p.params) p.params args (.value ()) e ∧
      Checked p e.globals p.post events := by
  obtain ⟨l,first,globals,after,start,call,checks,order⟩ := ok
  cases l with
  | entered e => cases gen.symm.trans start.entered.1
  | failed kind e =>
    cases call with
    | caught expected => cases direct.symm.trans expected
  | suspended e =>
    obtain ⟨_,args,actual,bindings⟩ := start.suspended
    obtain ⟨trace,state⟩ := call.no_resume stopped
    cases trace
    cases state
    cases order
    exact ⟨args,e,actual,bindings,checks⟩

theorem Completes.resumed {p events} (ok : Completes p events)
    (resume : p.call.resume = true) (direct : p.call.catches = none) :
    p.callee.site.deferred = true ∧
      ∃ args e first final post, actuals p.setup p.call.args = some args ∧
        Bound (Env.enter p.setup p.params) p.params args (.value ()) e ∧
        Ran e p.body first final ∧ Checked p final.globals p.post post ∧
        events = first ++ post := by
  obtain ⟨l,first,globals,after,start,call,checks,order⟩ := ok
  cases call with
  | caught expected => cases direct.symm.trans expected
  | ordinary _ stopped | paused _ stopped => cases resume.symm.trans stopped
  | resumed _ _ body =>
    obtain ⟨gen,args,actual,bindings⟩ := start.suspended
    exact ⟨gen,args,_,first,_,after,actual,bindings,body,checks,order⟩

theorem Program.sound {p : Program} (ok : p.check = true) : ∃ events, Completes p events := by
  rw [check] at ok
  cases result : p.run with
  | none => rw [result] at ok; cases ok
  | some events => exact ⟨events,completed result⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body ts p, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Runtime.Lex.Scanned false false (bytes body) ts ∧
    parse ts = some p ∧ p.globalNames.Nodup ∧ (p.params.map Formal.name).Nodup ∧
    p.post ≠ [] ∧ ∃ events, Completes p events

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parseOk : parse ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨globals,params,post⟩ := Program.distinct (parsed parseOk).2
  exact ⟨header,body,ts,p,congrArg (script strict) bind,comment,scanned tokens,
    parseOk,globals,params,post,Program.sound ok⟩
end JsProof.Test262.Defaults

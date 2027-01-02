import FlowClassSeriesReady

/-! Expose the final registry, but carry every intermediate heap through closure allocation and ordinary assignment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSeries.SeriesFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open RegExpClosures (localVar write read_back)
open RegExpResult (Frame start closure)
open RegExpResult.ResultFlow (Build boot heap env field field_effect object object_effect object_iff
  create_iff assign_iff load_effect)
open RegExpArray.ArrayFlow (create create_effect)
open RegExpIterator (functionPrototype)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open StringMatchIterator (builtinExec)
open RegExpExec (lastKey execKey)
variable {h t : World} {c : Context} {p : Program} {plan : Plan}
  {name : String} {pat : RegExpSyntax.Literal} {rule : Rule} {r : Frame}

def install (rx : RegExpCursor.Context) (flags : Text) (name : String)
    (rule : Rule) : Build Context :=
  (heap.embed (allocate (proto functionPrototype))).bind fun fn =>
    if fn = builtinExec then .blocked "unexpected built-in identity"
    else (heap.embed (assign rx.id execKey (.object fn))).bind fun _ =>
      .read fun r => .done ⟨⟨rx,flags⟩,fn,name,r.env.methods,rule⟩

def launch (pat : RegExpSyntax.Literal) (name : String) (plan : Plan) : Build Context :=
  (heap.embed (create pat)).bind fun rx =>
  (initPlan name plan).bind fun rule => install rx pat.flags name rule

def exportHeap (p : Context × Frame) := (p.1,p.2.heap)

theorem install_effect (rx flags name rule x) :
    (effect (install rx flags name rule) x).map exportHeap =
      let (fn,t) := closure x
      if fn = builtinExec then none
      else do
        let u ← RegExpMatchReject.put t rx.id execKey (.object fn)
        return (Context.mk ⟨rx,flags⟩ fn name x.env.methods rule,u) := by
  rw [install,sequence]
  have alloc : effect (heap.embed (allocate (proto functionPrototype))) x =
      some ((closure x).1,x.withHeap (closure x).2) := rfl
  rw [alloc]
  cases eq : closure x with
  | mk fn t =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    by_cases same : fn = builtinExec
    · rw [ite_eq_left same,ite_eq_left same];rfl
    rw [ite_eq_right same,ite_eq_right same,sequence,Flow.Linear.Cell.embedded]
    dsimp only [heap]
    rw [assign_effect]
    dsimp only [Frame.withHeap,Frame.heap]
    cases RegExpMatchReject.put t rx.id execKey (.object fn) <;> rfl

theorem launch_effect (pat name plan) :
    (effect (launch pat name plan) boot).map exportHeap = setup pat name plan := by
  rw [launch,sequence]
  have ready : effect (heap.embed (create pat)) boot =
      some ((RegExpCursor.create pat RegExpProtocol.initial).1,
        start (RegExpCursor.create pat RegExpProtocol.initial).2) := rfl
  rw [ready,setup]
  cases RegExpCursor.create pat RegExpProtocol.initial with
  | mk rx h =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,init_effect]
    rcases prepare name h plan with _ | ⟨rule,r⟩
    · rfl
    exact install_effect rx pat.flags name rule r

end JsProof.Test262.RegExpSeries.SeriesFlow

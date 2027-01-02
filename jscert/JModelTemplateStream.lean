import JModelTemplateRegistry
import JModelModuleLogic
import Test262TemplateFlowRun
import FlowLinearIsolate

/-!
An arbitrary stream of tag bodies. Each application requests its site,
executes the body in the resulting world and continues in the returned
frame. The trace records one concrete template pointer per source item.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateStream
open Test262 Test262.TemplateFlow
open TemplateValues.Template (base)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Objects (ObjectId)
variable {I : Type}

def next (m : Interpreter I) (x : TemplateFlow.Source I) : Code TemplateFlow.Frame ObjectId :=
  .read fun f =>
    (Flow.Linear.isolate f.world (TemplateRegistry.issue x.node base x.pieces)).bind fun pair =>
    Flow.Linear.fetch (m.eval x.action f pair.2 pair.1) fun t =>
      .write t (.done pair.1)

def stream (m : Interpreter I) : List (TemplateFlow.Source I) → Code TemplateFlow.Frame (List ObjectId)
  | [] => .done []
  | x::xs => (next m x).bind fun i => (stream m xs).bind fun ids => .done (i::ids)

theorem stream_eq (m : Interpreter I) (xs : List (TemplateFlow.Source I)) (f : TemplateFlow.Frame) :
    effect (stream m xs) f = TemplateFlow.run m xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [stream,Flow.Linear.sequence,next,effect,Flow.Linear.sequence,Flow.Linear.isolate_eq,
      TemplateRegistry.effect_eq,TemplateFlow.run]
    cases TemplateValues.Template.request f.world x.node base x.pieces with
    | none => rfl
    | some p =>
      obtain ⟨i,u⟩ := p
      dsimp only [Option.map_some,Bind.bind,Option.bind]
      rw [Flow.Linear.lookup]
      cases m.eval x.action f u i with
      | none => rfl
      | some t =>
        dsimp only [Bind.bind,Option.bind,effect]
        rw [Flow.Linear.sequence,ih]
        rfl

variable {m : Interpreter I} {xs : List (TemplateFlow.Source I)}
  {f z : TemplateFlow.Frame} {ids : List ObjectId}

theorem executed (initial : TemplateCache.Coherent f.world) :
    Ends (stream m xs) f ids z ↔ TemplateFlow.Trace m xs f ids z := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,stream_eq,TemplateFlow.run_iff initial]

theorem preserves (initial : TemplateCache.Coherent f.world) (ok : Ends (stream m xs) f ids z) :
    ids.length = xs.length ∧ TemplateCache.Advance f.world z.world ∧
    TemplateCache.Coherent z.world := by
  have path := (executed initial).mp ok
  exact ⟨path.size,path.advance,path.advance.coherent initial⟩

theorem append {ys : List (TemplateFlow.Source I)} :
    Ends (stream m (xs ++ ys)) f ids z ↔
      ∃ a b mid, Ends (stream m xs) f a mid ∧ Ends (stream m ys) mid b z ∧ ids = a ++ b := by
  induction xs generalizing f ids with
  | nil =>
    constructor
    · exact fun h => ⟨[],ids,f,AsyncMachine.relation.mpr .done,h,rfl⟩
    · rintro ⟨a,b,mid,init,tail,rfl⟩
      obtain ⟨rfl,rfl⟩ := AsyncMachine.unique init (AsyncMachine.relation.mpr .done)
      exact tail
  | cons x xs ih =>
    have split (ts : List (TemplateFlow.Source I)) (gs : List ObjectId) (endF : TemplateFlow.Frame) :
        Ends (stream m (x::ts)) f gs endF ↔
          ∃ i a t, Ends (next m x) f i t ∧ Ends (stream m ts) t a endF ∧ gs = i::a := by
      rw [stream,AsyncMachine.bind]
      constructor
      · rintro ⟨i,t,first,rest⟩
        obtain ⟨a,u,last,stop⟩ := AsyncMachine.bind.mp rest
        obtain ⟨rfl,rfl⟩ := AsyncMachine.unique stop (AsyncMachine.relation.mpr .done)
        exact ⟨i,a,t,first,last,rfl⟩
      · rintro ⟨i,a,t,first,last,rfl⟩
        exact ⟨i,t,first,AsyncMachine.bind.mpr ⟨a,endF,last,AsyncMachine.relation.mpr .done⟩⟩
    rw [List.cons_append,split]
    constructor
    · rintro ⟨i,tail,t,head,path,rfl⟩
      obtain ⟨a,b,mid,h,g,rfl⟩ := ih.mp path
      exact ⟨i::a,b,mid,(split ..).mpr ⟨i,a,t,head,h,rfl⟩,g,rfl⟩
    · rintro ⟨a,b,mid,h,g,rfl⟩
      obtain ⟨i,tail,t,head,path,rfl⟩ := (split ..).mp h
      exact ⟨i,tail++b,t,head,ih.mpr ⟨tail,b,mid,path,g,rfl⟩,rfl⟩

end JsProof.JSCert.Registered.TemplateStream

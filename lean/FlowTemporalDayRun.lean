import FlowTemporalDayStart

/-!
Run over the caller's world, calendar table and global object.
The endpoint relation includes the actual final lexical environment.
A canonical trace is constructed from the source-level arithmetic,
declaration discipline and realm preconditions alone.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDayComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalDay (Dates Statement Trial Extension)
variable {d : Dates} {ctx : TemporalDay.Program} {x : Trial} {xs ys : List Statement}
  {name : String}

def run (strict : Bool) (r : TemporalMerge.Realm) (ctx : TemporalDay.Program)
    (target : Object) (f : Env) : Plan S :=
  capture fun w a =>
    let opt := w.heap.nodes.length
    choose fun e =>
      after (seq (start strict r ctx target opt e)
        (steps strict r ctx.params opt e ctx.statements f)) <|
          fun t b => Extension w a t b ∧
            (∃ d, TemporalDay.State r ctx.params opt d f t b) ∧ f.target = target

def Executed (strict : Bool) (r : TemporalMerge.Realm) (ctx : TemporalDay.Program)
    (target : Object) (w : World S) (a : Calendars) (f : Env) (t : World S) (b : Calendars) :=
  let opt := w.heap.nodes.length
  let u := w.push (TemporalMerge.options r.base) none
  ∃ e d, TemporalDay.Started strict ctx target e opt ∧
    TemporalDay.Executes strict r ctx.params opt e u a ctx.statements f t b ∧
    Extension w a t b ∧ TemporalDay.State r ctx.params opt d f t b ∧ f.target = target

theorem execution_iff :
    Pass (run strict r ctx target f) w a t b ↔ Executed strict r ctx target w a f t b := by
  rw [run,capture_iff,choose_iff]
  constructor
  · rintro ⟨e,ran⟩
    obtain ⟨both,keep,⟨d,state⟩,same⟩ := after_iff.mp ran
    obtain ⟨u,l,first,steps⟩ := seq_iff.mp both
    obtain ⟨init,_,rfl,rfl⟩ := start_iff.mp first
    exact ⟨e,d,init,steps_iff.mp steps,keep,state,same⟩
  · rintro ⟨e,d,init,steps,keep,state,same⟩
    exact ⟨e,after_iff.mpr ⟨seq_iff.mpr ⟨_,_,start_iff.mpr
      ⟨init,rfl,rfl,rfl⟩,steps_iff.mpr steps⟩,keep,⟨d,state⟩,same⟩⟩

def canonical (strict : Bool) (r : TemporalMerge.Realm) (ctx : TemporalDay.Program)
    (target : Object) (w : World S) (a : Calendars) : Option (Image S) := do
  let e ← scope strict ctx target w.heap.nodes.length
  history r ctx.params (fun _ => none) e (w.push (TemporalMerge.options r.base) none) a ctx.statements

theorem canonical_result (strict : Bool) (ok : TemporalDay.check ctx)
    (live : TemporalMerge.Live r ctx.params w) (target : Object) (a : Calendars) :
    ∃ d f t b, canonical strict r ctx target w a = some (d,f,t,b) ∧
      Pass (run strict r ctx target f) w a t b ∧
      TemporalDay.State r ctx.params w.heap.nodes.length d f t b ∧
      Executed strict r ctx target w a f t b := by
  obtain ⟨names,body⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨e,image,init,ready,pending,ext,bound⟩ := start_exact strict target live a names
  obtain ⟨d,f,t,b,result,ran,more,state,same⟩ := history_exact strict ready pending body
  have steps : Pass (run strict r ctx target f) w a t b :=
    capture_iff.mpr (choose_iff.mpr ⟨e,after_iff.mpr ⟨seq_iff.mpr ⟨_,_,init,ran⟩,
      ext.trans more,⟨d,state⟩,same.trans bound⟩⟩)
  exact ⟨d,f,t,b,Assign.bind_some_iff.mpr ⟨_,image,result⟩,steps,state,execution_iff.mp steps⟩

end JsProof.Test262.TemporalDayComposition

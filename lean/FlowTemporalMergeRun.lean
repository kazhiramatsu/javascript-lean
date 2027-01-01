import FlowTemporalMergeFactory

/-!
Public execution equivalence at fixed endpoints. The instructions
interleave option allocation and lexical initialization. Forgetting
the final environment recovers the existential Bindings clause.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMergeComposition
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
open TemporalMerge (Trial Ready)
variable {ctx : TemporalMerge.Program} {x : Trial} {xs ys : List Trial}
  {name : String}

def run (strict : Bool) (r : TemporalMerge.Realm) (ctx : TemporalMerge.Program)
    (target : Object) (f : Env) : Plan S :=
  capture fun w _ =>
    let opt := w.heap.nodes.length
    choose fun id => choose fun v =>
      after (seq (factory strict r ctx target opt id v f)
        (steps r ctx.params id opt v ctx.trials))
        (fun t b => w.extendsHeap t ∧ Ready r ctx.params v id opt t b)

def Executed (strict : Bool) (r : TemporalMerge.Realm) (ctx : TemporalMerge.Program)
    (target : Object) (w : World S) (a : Calendars) (t : World S) (b : Calendars) :=
  ∃ id opt v u, TemporalMerge.Bindings strict target ctx.receiver opt id ∧
    TemporalMerge.Initial strict r ctx v w a id opt u ∧
    TemporalMerge.Runs r ctx.params v id opt u (put a id ctx.system) ctx.trials t b ∧
    w.extendsHeap t ∧ Ready r ctx.params v id opt t b

theorem execution_iff :
    (∃ f, Pass (run strict r ctx target f) w a t b) ↔ Executed strict r ctx target w a t b := by
  constructor
  · rintro ⟨f,ran⟩
    rw [run,capture_iff,choose_iff] at ran
    obtain ⟨id,more⟩ := ran
    obtain ⟨v,last⟩ := choose_iff.mp more
    rw [after_iff,seq_iff] at last
    obtain ⟨⟨u,l,first,tail⟩,keep,ready⟩ := last
    obtain ⟨⟨e,start,finish⟩,init,rfl⟩ := factory_iff.mp first
    exact ⟨id,_,v,u,bindings_iff.mp ⟨e,f,start,finish⟩,init,steps_iff.mp tail,keep,ready⟩
  · rintro ⟨id,opt,v,u,bind,init,steps,keep,ready⟩
    have eq := init.options
    subst opt
    obtain ⟨e,f,start,finish⟩ := bindings_iff.mpr bind
    exact ⟨f,capture_iff.mpr (choose_iff.mpr ⟨id,choose_iff.mpr ⟨v,after_iff.mpr ⟨seq_iff.mpr
      ⟨_,_,factory_iff.mpr ⟨⟨e,start,finish⟩,init,rfl⟩,steps_iff.mpr steps⟩,keep,ready⟩⟩⟩)⟩

def canonical (strict : Bool) (r : TemporalMerge.Realm) (ctx : TemporalMerge.Program)
    (target : Object) (w : World S) (a : Calendars) : Option (Env × World S × Calendars) := do
  let opt := w.heap.nodes.length
  let (id,v,u,l) ← TemporalWith.fromFields r ctx.params ctx.input
    (w.push (TemporalMerge.options r.base) none) a
  let f ← scope strict target ctx.receiver opt id
  let (t,b) ← history r ctx.params v ctx.trials u l
  return (f,t,b)

theorem canonical_image (ran : Pass (run strict r ctx target f) w a t b) :
    canonical strict r ctx target w a = some (f,t,b) := by
  rw [run,capture_iff,choose_iff] at ran
  obtain ⟨id,more⟩ := ran
  obtain ⟨v,last⟩ := choose_iff.mp more
  obtain ⟨both,_⟩ := after_iff.mp last
  obtain ⟨u,l,first,tail⟩ := seq_iff.mp both
  obtain ⟨⟨e,start,finish⟩,init,rfl⟩ := factory_iff.mp first
  have built := TemporalWith.from_image ((TemporalWith.newDate_iff
    (a:=a) (p:=ctx.params) (r:=r) (fields:=ctx.input)).mpr ⟨init.build.2.2,init.created,rfl⟩)
  exact Assign.bind_some_iff.mpr ⟨_,built,Assign.bind_some_iff.mpr
    ⟨_,scope_image start finish,Assign.bind_some_iff.mpr ⟨_,history_image tail,rfl⟩⟩⟩

theorem deterministic (first : Pass (run strict r ctx target f) w a t b)
    (other : Pass (run strict r ctx target g) w a u l) : f = g ∧ t = u ∧ b = l := by
  obtain ⟨env,same⟩ := Prod.mk.inj (Option.some.inj ((canonical_image first).symm.trans
    (canonical_image other)))
  exact ⟨env,Prod.mk.inj same⟩

theorem unique (first : Executed strict r ctx target w a t b)
    (other : Executed strict r ctx target w a u l) : t = u ∧ b = l := by
  obtain ⟨_,left⟩ := execution_iff.mpr first
  obtain ⟨_,right⟩ := execution_iff.mpr other
  exact (deterministic left right).2

end JsProof.Test262.TemporalMergeComposition

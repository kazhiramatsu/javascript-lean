import FlowTemporalMergeRun

/-!
Source-bound file equivalence and constructive execution for the
normal updates and TypeError cases. Within this grammar each input
world and global object determine the entire output, including the
internal slots, symbol supply and final calendar map.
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

open TemporalMerge (Live)
open TemporalMerge.Example (world realm)

structure File (strict : Bool) (ctx : TemporalMerge.Program) : Prop where
  factory : ctx.params.factory.Listed
  method : ctx.params.site.target.Listed
  possible : Live realm ctx.params (world ctx.params)
  execute : ∀ (S : Type) (w : World S) (a : Calendars) (r : TemporalMerge.Realm) (target : Object),
    Live r ctx.params w → ∃ f t b, TemporalDense.Pass (run strict r ctx target f) w a t b

theorem file_iff :
    File strict ctx ↔ TemporalMerge.Verified strict ctx := by
  constructor
  · intro h
    refine ⟨h.factory,h.method,h.possible,?_⟩
    intro S w a r target live
    obtain ⟨f,t,b,ran⟩ := h.execute S w a r target live
    obtain ⟨id,opt,v,u,executed⟩ := execution_iff.mp ⟨f,ran⟩
    exact ⟨id,opt,v,u,t,b,executed⟩
  · intro h
    refine ⟨h.factory,h.method,h.possible,?_⟩
    intro S w a r target live
    obtain ⟨id,opt,v,u,t,b,executed⟩ := h.execute S w a r target live
    obtain ⟨f,ran⟩ := (execution_iff (ctx:=ctx) (target:=target) (r:=r)
      (strict:=strict) (w:=w) (a:=a) (t:=t) (b:=b)).mpr ⟨id,opt,v,u,executed⟩
    exact ⟨f,t,b,ran⟩

theorem canonical_result (strict : Bool) (ok : TemporalMerge.check ctx)
    (live : Live r ctx.params w) (target : Object) (a : Calendars) :
    ∃ f t b, canonical strict r ctx target w a = some (f,t,b) ∧
      TemporalDense.Pass (run strict r ctx target f) w a t b ∧
      Executed strict r ctx target w a t b := by
  obtain ⟨name,tested⟩ := Bool.and_eq_true_iff.mp ok
  cases h : createDate ctx.system ctx.kind ctx.input with
  | none => rw [h] at tested; contradiction
  | some v =>
    rw [h] at tested
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp tested
    obtain ⟨id,opt,u,init⟩ := TemporalMerge.initial (p:=ctx) strict live a h one
    have eq := init.options
    subst opt
    obtain ⟨e,f,start,finish⟩ := bindings_iff.mpr
      (TemporalMerge.bindings strict target w.heap.nodes.length id (of_decide_eq_true name))
    obtain ⟨t,b,ran,keep,last⟩ := history_exact init.ready rest
    have pass : TemporalDense.Pass (run strict r ctx target f) w a t b :=
      capture_iff.mpr (choose_iff.mpr ⟨id,choose_iff.mpr ⟨v,after_iff.mpr ⟨seq_iff.mpr
        ⟨_,_,factory_iff.mpr ⟨⟨e,start,finish⟩,init,rfl⟩,ran⟩,World.append init.kept keep,last⟩⟩⟩)
    exact ⟨f,t,b,canonical_image pass,pass,execution_iff.mp ⟨_,pass⟩⟩

theorem constructed (strict : Bool) (ok : TemporalMerge.check ctx) : File strict ctx := by
  refine ⟨TemporalBuiltin.listed (TemporalMerge.known ctx.kind).1,
    TemporalBuiltin.listed (TemporalMerge.known ctx.kind).2,TemporalMerge.Example.live _,?_⟩
  intro S w a r target live
  obtain ⟨f,t,b,_,ran,_⟩ := canonical_result strict ok live target a
  exact ⟨f,t,b,ran⟩

theorem computed_iff (ok : TemporalMerge.check ctx) (live : Live r ctx.params w) :
    canonical strict r ctx target w a = some (f,t,b) ↔
    TemporalDense.Pass (run strict r ctx target f) w a t b := by
  refine ⟨fun image => ?_,canonical_image⟩
  obtain ⟨g,u,l,out,run,_⟩ := canonical_result strict ok live target a
  cases Option.some.inj (image.symm.trans out)
  exact run

def Pass (mode : Bool) (effective : String) :=
  ∃ ts p, LexedWith TemporalMerge.lexAll mode effective ts ∧
    TemporalMerge.parse ts = some p ∧ File mode p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalMerge.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : TemporalMerge.Tokens} {p : TemporalMerge.Program}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : TemporalMerge.lexAll body = .ok ts) (parsed : TemporalMerge.parse ts = some p)
    (ok : TemporalMerge.check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ raw comment tokens strict,parsed,constructed strict ok⟩

end JsProof.Test262.TemporalMergeComposition

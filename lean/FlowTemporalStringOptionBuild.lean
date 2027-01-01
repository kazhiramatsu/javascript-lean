import FlowTemporalStringOptionRun

/-!
Build an invocation without requiring a completed legacy run. All
intermediate heaps arise from the supply, provided argument, actual
bag allocation, optional copy, throw or emission.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOptionComposition
open Objects Objects.Temporal Objects.Temporal.CoerceOption TemporalStringOption
open Objects.Temporal.Options (Step Field ascii)
open TemporalInvalid (Realm Live)
open TemporalTypes (TypeErrorInfo Global)
open TemporalRound (Held Created Converted Point)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff allocate allocate_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Rounding (Mode)
variable {p : TemporalStringOption.Program} {a b : Point} {out : TemporalStringOption.Output}
  {arg : Option Point} {m : Mode} {u : Text} {args actual : List V} {x : V}
  {S : Type} {sys : Machine S} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId}
  {w t v z y : World S} {strict : Bool} {s : Sample} {f : Family}

theorem entry_exists (strict : Bool) (g : Global r e p.site w) (clean : Clear r w)
    (ctx : Bound r w p a arg i args) (s : Sample) :
    ∃ j x v, Flow.Runs sys (entry strict r p a arg i args s) w (j,x) v ∧
      Opened strict r p a arg i args s w j x v := by
  obtain ⟨x,t,init,wt⟩ := TemporalStringOption.supply r w s
  have before := ctx.later wt
  have live := (g.preserved wt).site
  obtain ⟨actual,y,sent,ty⟩ := provide (clean.preserved wt) before.admitted
  let j := y.heap.nodes.length
  let u := y.push (config r p.bag x) none
  have active := before.later (World.append ty (World.push_preserves y (config r p.bag x) none))
  obtain ⟨z,copy,_⟩ := TemporalStringOption.operand active.other
  have opened : Opened strict r p a arg i args s w j x z :=
    ⟨t,actual,y,u,init,before,live.resolved strict,live.callable,
      before.ready.method live (member p),sent,rfl,rfl,
      TemporalInvalid.enters active.ready _,active.self.slot,copy⟩
  exact ⟨_,_,_,(entry_iff clean ctx).mpr opened,opened⟩

theorem rejected_vm (strict : Bool) (g : Global r e p.site w) (clean : Clear r w)
    (ctx : Bound r w p a arg i args) (h : Checked p m u a arg out)
    (mem : s ∈ negatives) :
    ∃ t, Flow.Runs sys (trial strict r e p a arg i args s) w () t ∧ w.extendsHeap t := by
  obtain ⟨_,_,_,start,opened⟩ := entry_exists (sys := sys) strict g clean ctx s
  obtain ⟨ext,_,seen,_⟩ := exposed clean opened
  obtain ⟨t,caught,more⟩ := TemporalTypes.caught (g.preserved ext) (exception (fault s))
  have bad := CoerceOption.failed h.order mem
  refine ⟨t,Flow.Runs.bind_iff.mpr ⟨_,_,start,?_⟩,World.append ext more⟩
  exact (convert_iff h.order.text (origin opened) seen).mpr
    ⟨bad.prefixReads,bad.observed,handle_iff.mpr ⟨bad.abrupt,caught⟩⟩

theorem walk_vm (strict : Bool) (g : Global r e p.site w) (clean : Clear r w)
    (ctx : Bound r w p a arg i args) (h : Checked p m u a arg out)
    (xs : List Sample) (all : ∀ s, s ∈ xs → s ∈ negatives) :
    ∃ t, Flow.Runs sys (trials strict r e p a arg i args xs) w () t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons s xs ih =>
    obtain ⟨_,one,ext⟩ := rejected_vm (sys := sys) strict g clean ctx h (all s (.head xs))
    obtain ⟨_,tail,more⟩ := ih (g.preserved ext) (clean.preserved ext) (ctx.later ext)
      (fun _ used => all _ (.tail _ used))
    exact ⟨_,Flow.Series.cons.mpr ⟨_,one,tail⟩,World.append ext more⟩

theorem observe_vm (strict : Bool) (g : Global r e p.site w) (clean : Clear r w)
    (ctx : Bound r w p a arg i args) (h : Checked p m u a arg out) :
    ∃ z, Flow.Runs sys (observer strict r p a arg i args out) w () z := by
  obtain ⟨_,_,v,start,opened⟩ := entry_exists (sys := sys) strict g clean ctx .observer
  obtain ⟨_,_,vis,_⟩ := exposed clean opened
  obtain ⟨_,z,value,_⟩ := TemporalStringOption.emit r v h.evaluation.valid
  exact ⟨z,Flow.Runs.bind_iff.mpr ⟨_,_,start,
    (normal_iff h.order.text (origin opened) vis).mpr
      ⟨CoerceOption.accepted h.order,⟨_,value⟩,rfl⟩⟩⟩

theorem constructed (strict : Bool) (g : Global r e p.site w) (clean : Clear r w)
    (h : Checked p m u a arg out) :
    ∃ z, TemporalWorld.Trace (compile strict r e p out) w (a,arg) z := by
  obtain ⟨i,args,t,made,ctx,wt⟩ := TemporalStringOption.setup r w h.evaluation
  obtain ⟨v,first,tv⟩ := walk_vm (sys := TemporalWorld.system) strict
    (g.preserved wt) (clean.preserved wt) ctx h negatives (fun _ mem => mem)
  have wv := World.append wt tv
  obtain ⟨z,last⟩ := observe_vm (sys := TemporalWorld.system) strict
    (g.preserved wv) (clean.preserved wv) (ctx.later tv) h
  exact ⟨z,TemporalWorld.trace_iff.mpr (Flow.Runs.bind_iff.mpr
    ⟨(a,arg,i,args),t,prepare_iff.mpr made,seq_iff.mpr
      ⟨z,seq_iff.mpr ⟨v,first,last⟩,.done⟩⟩)⟩

end JsProof.Test262.TemporalStringOptionComposition

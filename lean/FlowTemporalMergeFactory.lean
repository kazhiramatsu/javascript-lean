import FlowTemporalMergeBindings

/-!
Interleave the reserve trace with the options allocation. A
declaration failure precedes that allocation. The receiver remains
unreadable through factory lookup and field evaluation. Only after
initialization does the initial helper project the new date.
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

open Flow.Counter (edit)
open TemporalBoundaryComposition (observe observe_iff)

def openScope (strict : Bool) (r : TemporalMerge.Realm) (target : Object)
    (name : String) (opt : ObjectId) (e : Env) : Plan S :=
  choose fun u => choose fun v =>
    before (fun _ _ => Flow.Counter.Trace
      (edit fun s => s.declare (.script strict) (key "options") .constant) ⟨target,[]⟩ () u) <|
    before (fun _ _ => Flow.Counter.Trace
      (edit fun s => s.declare (.script strict) (key name) .constant) u () v) <|
    after (push (TemporalMerge.options r.base) opt) fun _ _ =>
      Flow.Counter.Trace (edit fun s => s.initialize (key "options") (.object opt)) v () e ∧
      Flow.Counter.Trace (Flow.Counter.see strict (key "options") (.object opt)) e () e ∧
      e.read (.script strict) (key name) = none

theorem openScope_iff :
    Pass (openScope strict r target name opt e) w a t b ↔
    Start strict target name opt e ∧ opt = w.heap.nodes.length ∧
      t = w.push (TemporalMerge.options r.base) none ∧ b = a := by
  rw [openScope,choose_iff,Start,reserve,Flow.Counter.seq_iff]
  constructor
  · rintro ⟨u,first⟩
    obtain ⟨v,run⟩ := choose_iff.mp first
    rw [before_iff,before_iff,after_iff,push_iff] at run
    obtain ⟨one,two,alloc,init,reads⟩ := run
    exact ⟨⟨⟨u,one,Flow.Counter.seq_iff.mpr ⟨v,two,init⟩⟩,reads⟩,alloc⟩
  · rintro ⟨⟨⟨u,one,more⟩,reads⟩,alloc⟩
    obtain ⟨v,two,init⟩ := Flow.Counter.seq_iff.mp more
    exact ⟨u,choose_iff.mpr ⟨v,before_iff.mpr ⟨one,before_iff.mpr
      ⟨two,after_iff.mpr ⟨push_iff.mpr alloc,init,reads⟩⟩⟩⟩⟩

def factory (strict : Bool) (r : TemporalMerge.Realm) (ctx : TemporalMerge.Program)
    (target : Object) (opt id : ObjectId) (v : DateValue) (f : Env) : Plan S :=
  capture fun w _ =>
    choose fun e =>
      seq (openScope strict r target ctx.receiver opt e) <|
      before (fun u _ => OptionAt r.base u opt) <|
      resolve strict r.root r.factory ctx.params.factory <|
      after (seq (TemporalWith.newDate r ctx.params ctx.input opt id v)
        (before (fun _ _ => Finish strict target ctx.receiver opt id e f)
          (observe ctx.params ctx.initial v)))
        (fun t b => w.extendsHeap t ∧ Ready r ctx.params v id opt t b)

theorem factory_iff :
    Pass (factory strict r ctx target opt id v f) w a t b ↔
    (∃ e, Start strict target ctx.receiver opt e ∧ Finish strict target ctx.receiver opt id e f) ∧
    TemporalMerge.Initial strict r ctx v w a id opt t ∧ b = put a id ctx.system := by
  rw [factory,capture_iff,choose_iff]
  constructor
  · rintro ⟨e,run⟩
    obtain ⟨u,l,first,tail⟩ := seq_iff.mp run
    obtain ⟨start,eq,rfl,rfl⟩ := openScope_iff.mp first
    rw [before_iff,resolve_iff,after_iff,seq_iff] at tail
    obtain ⟨options,path,⟨m,h,made,last⟩,kept,ready⟩ := tail
    obtain ⟨build,resolved,rfl⟩ := TemporalWith.newDate_iff.mp made
    rw [before_iff,observe_iff] at last
    obtain ⟨finish,read,rfl,rfl⟩ := last
    exact ⟨⟨e,start,finish⟩,⟨eq,⟨options,path,build⟩,resolved,read,kept,ready⟩,rfl⟩
  · rintro ⟨⟨e,start,finish⟩,h,rfl⟩
    obtain ⟨options,path,build⟩ := h.build
    exact ⟨e,seq_iff.mpr ⟨_,_,openScope_iff.mpr ⟨start,h.options,rfl,rfl⟩,
      before_iff.mpr ⟨options,resolve_iff.mpr ⟨path,after_iff.mpr
        ⟨seq_iff.mpr ⟨_,_,TemporalWith.newDate_iff.mpr ⟨build,h.created,rfl⟩,
          before_iff.mpr ⟨finish,observe_iff.mpr ⟨h.read,rfl,rfl⟩⟩⟩,h.kept,h.ready⟩⟩⟩⟩⟩

end JsProof.Test262.TemporalMergeComposition

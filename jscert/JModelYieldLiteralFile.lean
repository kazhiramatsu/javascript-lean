import JModelYieldLiteralChoice
import JModelPipeline

/-!
Two real generator requests surround the test or template evaluation. The same saved continuation and the updated heap enter the second request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralClient
open Test262 Objects
open GeneratorMeta (V key flag)
open YieldLiteral (Memory Form)
open Flow (Runs)
open Flow.Linear (Code machine effect)

open YieldLiteral (Fields Stepped marks initial)

def program (p : YieldLiteral.Plan) (choice : Option Metadata) : Task (List V) :=
  (advance .undef).bind fun first => .read fun t =>
    (paused p.form choice first.2).bind fun checked => .read fun m =>
      (advance (p.form.input m.store)).bind fun last => .read fun u =>
        .done (marks (YieldLiteral.start p) t.store u.store first.1 checked last.1 last.2)

def Report (p : YieldLiteral.Plan) (choice : Option Metadata) (vs : List V) (u : YieldLiteral.State) :=
  YieldControl.Trace protocol.methods (program p choice) (initial p) vs u

variable {p : YieldLiteral.Plan} {vs : List V} {u : YieldLiteral.State} {choice : Option Metadata}

theorem report_iff : Report p choice vs u ↔
    ∃ i t b v seen m j d w,
      Stepped (initial p) .undef i t ∧ Fields t.store i b v ∧
      Runs machine (review p.form choice v) t.store seen m ∧
      Stepped ⟨t.phase,m⟩ (p.form.input m) j u ∧ Fields u.store j d w ∧
      vs = marks (YieldLiteral.start p) t.store u.store b seen d w := by
  rw [Report,YieldControl.execution,program,Runs.bind_iff]
  constructor
  · rintro ⟨⟨b,v⟩,t,first,more⟩
    obtain ⟨i,run,fields⟩ := advance_iff.mp first
    obtain ⟨seen,mid,check,rest⟩ := Runs.bind_iff.mp (Runs.read_iff.mp more)
    obtain ⟨m,checked,rfl⟩ := paused_iff.mp check
    obtain ⟨⟨d,w⟩,_,second,endRun⟩ := Runs.bind_iff.mp (Runs.read_iff.mp rest)
    obtain ⟨j,call,last⟩ := advance_iff.mp second
    cases (Runs.read_iff.mp endRun)
    exact ⟨i,t,b,v,seen,m,j,d,w,run,fields,checked,call,last,rfl⟩
  · rintro ⟨i,t,b,v,seen,m,j,d,w,first,fields,check,call,last,rfl⟩
    exact ⟨(b,v),t,advance_iff.mpr ⟨i,first,fields⟩,.read (Runs.bind_iff.mpr
      ⟨seen,⟨t.phase,m⟩,paused_iff.mpr ⟨_,check,rfl⟩,.read (Runs.bind_iff.mpr
        ⟨(d,w),u,advance_iff.mpr ⟨j,call,last⟩,.read .done⟩)⟩)⟩

def Compatible (p : YieldLiteral.Plan) (vs : List V) := ∃ choice u, Report p choice vs u

theorem compatible_iff : Compatible p vs ↔ YieldLiteral.Ran p vs := by
  constructor
  · rintro ⟨choice,u,trace⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,a,b,c,d,e,f⟩ := report_iff.mp trace
    exact ⟨_,_,_,_,_,_,_,_,_,_,a,b,choices.mp ⟨choice,c⟩,d,e,f⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,a,b,c,d,e,f⟩
    obtain ⟨choice,ran⟩ := choices.mpr c
    exact ⟨choice,_,report_iff.mpr ⟨_,_,_,_,_,_,_,_,_,a,b,ran,d,e,f⟩⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {strict : Bool} {src : String} :
    YieldLiteral.Pass strict src ↔ Accepted sys w YieldLiteral.lexAll YieldLiteral.parse strict src
      (fun p => Compatible p.plan (YieldLiteral.answers p)) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl compatible_iff.symm)

end JsProof.JSCert.Registered.LiteralClient

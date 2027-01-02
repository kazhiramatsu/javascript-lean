import JModelSeries
import Test262StackProxy

/-!
One program can issue several setter calls. A later proxy is constructed
on the resulting heap of its predecessor. A thrown value can therefore
refer to a freshly allocated error, with its exact identity preserved.
No intermediate heap is supplied by the caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.StackWrites
open JsProof.Test262
open Test262.StackProxy
open Test262.StackAccess (V)
open Test262.ErrorRender (text)
open JsProof.Values (Text)
variable {W Q R : Type} {sys : Flow.System W Q R} {state : W} {strict : Bool} {src : String}

structure Call where
  create : World → World
  setup : StackProxy.Setup
  argument : Text
  result : Objects.Completion V

def perform (h : World) (c : Call) (t : World) :=
  P.Applied (ops c.setup) 2 c.setup.proxy (text c.argument) (c.create h) (c.result,t)

theorem called {h c t} :
    perform h c t ↔ invoke c.setup (c.create h) c.argument = some (c.result,t) :=
  invoke_iff.symm

theorem deterministic {h c t u} (one : perform h c t) (two : perform h c u) : t = u :=
  (Prod.mk.inj (Option.some.inj ((called.mp one).symm.trans (called.mp two)))).2

theorem final_unique {h t u cs}
    (one : Series.Path perform h cs t) (two : Series.Path perform h cs u) : t = u := by
  induction cs generalizing h with
  | nil => exact (Series.empty.mp one).symm.trans (Series.empty.mp two)
  | cons c cs ih =>
    obtain ⟨a,before,tail⟩ := Series.cons.mp one
    obtain ⟨b,again,rest⟩ := Series.cons.mp two
    cases deterministic before again
    exact ih tail rest

def rejecting (v msg w : Text) : List Call :=
  [⟨id,a₀,v,.typeError⟩,
   ⟨fun h => spawn h (old msg) .reject .write,b₀ v msg,w,.typeError⟩]

def failing (arg v msg w : Text) : List Call :=
  [⟨id,query₀,arg,.throwValue (.object query.nodes.length)⟩,
   ⟨fun h => spawn h plain .sudden .define,add₀,v,.throwValue (.object (adding v).nodes.length)⟩,
   ⟨fun h => spawn h (old msg) .sudden .write,put₀ v msg,w,
      .throwValue (.object (putOne v msg).nodes.length)⟩]

def pair (v msg w : Text) : List Call :=
  [⟨id,single,v,.normal .undef⟩,
   ⟨fun h => spawn h (old msg) .logWrite .write,next v msg,w,.normal .undef⟩]

def chain : StackProxy.Program → Prop
  | .reject v msg w => Series.Path perform a (rejecting v msg w) (b v msg)
  | .throws arg v msg w => Series.Path perform query (failing arg v msg w) (thrown (putOne v msg))
  | .wrap v .. => Series.Path perform wrap [⟨id,outer,v,.normal .undef⟩] (done v)
  | .pair v _ _ msg w .. => Series.Path perform initial (pair v msg w) (final v msg w)

theorem observed {p : StackProxy.Program} (run : Run p) : chain p := by
  cases p with
  | reject v msg w =>
    change Refused v msg w at run
    exact Series.cons.mpr ⟨left v,called.mpr run.leftThrows,
      Series.one.mpr (called.mpr run.rightThrows)⟩
  | throws arg v msg w =>
    change Abrupt arg v msg w at run
    exact Series.cons.mpr ⟨thrown query,called.mpr run.early,
      Series.cons.mpr ⟨thrown (adding v),called.mpr run.middle,
        Series.one.mpr (called.mpr run.last)⟩⟩
  | wrap v _ _ =>
    change Wrapped v ∧ _ at run
    exact Series.one.mpr (called.mpr run.1.returned)
  | pair v _ _ msg w _ _ =>
    change Logs v msg w at run
    exact Series.cons.mpr ⟨updated v,called.mpr run.ran.first.returns,
      Series.one.mpr (called.mpr run.ran.returns)⟩

theorem complete {mode p} : Observed mode p ↔
    StackAccess.Visible .set ∧ Run p ∧ chain p ∧ Tests mode p :=
  ⟨fun ⟨vis,run,tests⟩ => ⟨vis,run,observed run,tests⟩, fun ⟨vis,run,_,tests⟩ => ⟨vis,run,tests⟩⟩

theorem file {mode} :
    Pass mode strict src ↔ Accepted sys state lex parse strict src
      (fun p => StackAccess.Visible .set ∧ Run p ∧ chain p ∧ Tests mode p) :=
  Series.file (fun _ => complete)

end JsProof.JSCert.Registered.StackWrites

import FlowTryForInLoop
import Test262TryForIn

/-!
The validated heap supplies both the enumeration budget and the
descriptor facts. Catch runs on the outgoing state of the loop.
A list of commands transfers its most recent nonempty completion to
the suffix. The initial completion is the third initializer's value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryForInComposition
open Flow.Linear
open Values (Text)
open Objects.ForIn (still Cursor)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryLoop (Store Scope)
open TryLoopComposition (Atom Statement Represents build builds)
open TryForIn (Suite)
open ConcatScripts (Realm)
variable {s t : Store} {ctx : Setup} {b : Suite} {r : TryFlow.Result Atom}
  {scope : Scope} {xs : ThrowArray.Triple}

open TryForIn (Command lex parse check)
variable {cs ds : List Command} {v y : Atom} {p : TryForIn.Program}

def command (ctx : Setup) : Command → Statement
  | .basic stmt => build stmt
  | .plain b => loop ctx b
  | .wrapped b name handler =>
    TryLoopComposition.protect (loop ctx b) (.clause (some name)) (build handler)
      false (build TryForIn.empty)

theorem command_eq (ready : Ready ctx) (cmd) : Represents (command ctx cmd) (Command.run ctx cmd) := by
  cases cmd with
  | basic stmt => exact builds stmt
  | plain suite => exact loop_eq ready suite
  | wrapped suite k handler =>
    intro scope s
    exact TryLoopComposition.protect_eq (loop_eq ready suite) (builds handler)
      (builds TryForIn.empty) (.clause (some k)) false scope s

theorem command_iff {cmd} (ready : Ready ctx) (valid : ctx.Valid) :
    Trace (command ctx cmd scope) s r t ↔ Command.Exec ctx scope s (r,t) cmd := by
  rw [Trace,trace_iff,command_eq ready cmd scope s,TryForIn.command_iff valid]

def commands (ctx : Setup) : List Command → Atom → Code Store Atom
  | [],prior => .done prior
  | cmd::tail,prior => (command ctx cmd []).bind fun
    | .normal slot => commands ctx tail (slot.getD prior)
    | _ => .blocked "uncaught completion"

theorem commands_eq (ready : Ready ctx) (cs v s) :
    effect (commands ctx cs v) s = TryForIn.run ctx cs v s := by
  induction cs generalizing v s with
  | nil => rfl
  | cons cmd cs ih =>
    rw [commands,sequence,command_eq ready cmd [] s,TryForIn.run]
    apply continue_eq
    rintro ⟨out,u⟩
    cases out with
    | normal slot => exact ih _ _
    | _ => rfl

theorem commands_iff (ready : Ready ctx) (valid : ctx.Valid) :
    Trace (commands ctx cs v) s y t ↔ TryForIn.Statements ctx cs v s y t := by
  rw [Trace,trace_iff,commands_eq ready,TryForIn.run_iff valid]

theorem commands_append (ready : Ready ctx) (valid : ctx.Valid) :
    Trace (commands ctx (cs ++ ds) v) s y t ↔
    ∃ a w, Trace (commands ctx cs v) s a w ∧ Trace (commands ctx ds a) w y t := by
  rw [commands_iff ready valid]
  constructor
  · intro run
    induction cs generalizing v s with
    | nil => exact ⟨v,s,done_iff.mpr ⟨rfl,rfl⟩,(commands_iff ready valid).mpr run⟩
    | cons cmd cs ih =>
      rw [List.cons_append] at run
      cases run with
      | next first remaining =>
        obtain ⟨a,u,seq,last⟩ := ih remaining
        exact ⟨a,u,(commands_iff ready valid).mpr (.next first ((commands_iff ready valid).mp seq)),last⟩
  · rintro ⟨a,u,front,tail⟩
    rw [commands_iff ready valid] at front tail
    induction front with
    | done => exact tail
    | next first _ ih => exact .next first (ih tail)

def Observed (p : TryForIn.Program) : Prop :=
  ∃ ctx t, Trace (prepare p.xs) () ctx () ∧
    Trace (commands ctx p.code (.text p.xs.c)) TryForIn.start .undef t ∧
    p.code.any Command.isLoop = true ∧ 0 < t.tries ∧ 0 < t.compared ∧ t.failed = 0

theorem observed_iff : Observed p ↔ TryForIn.Observed p := by
  constructor
  · rintro ⟨world,t,init,steps,ok⟩
    obtain ⟨built,valid,ready⟩ := prepared init
    rw [Trace,Query.trace,prepare_eq] at init
    exact ⟨_,_,init,valid,built,(commands_iff ready valid).mp steps,ok⟩
  · rintro ⟨world,t,init,valid,_,steps,ok⟩
    have ran : Trace (prepare p.xs) () world () := by rw [Trace,Query.trace,prepare_eq,init]
    exact ⟨_,_,ran,(commands_iff (prepared ran).2.2 valid).mpr steps,ok⟩

theorem check_iff : check p = true ↔ Observed p :=
  TryForIn.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ TryForIn.Pass strict src := by
  constructor
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  TryForIn.replay (pass_iff.mp ok)

end JsProof.Test262.TryForInComposition

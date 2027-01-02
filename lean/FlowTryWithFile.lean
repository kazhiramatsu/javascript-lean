import FlowTryWithFinally
import FlowLinearIsolate
import Test262TryWith

/-!
Each property probe uses the preceding poststate and checks the
ordinary Get result. As in the restricted script, this read-only
observation discards its private Get poststate. All assignments and
all try/catch/finally statements instead pass on their full poststate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryWithComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryFlowComposition (Implements Block)
open ThrowAlias (World str field invoke)
open Values (Text)
open TryWith (ctx objectRecord V)
variable {s t : World} {v : V} {x : String}
open TryWith (Trial Payload)
variable {trial : Trial} {pre cleanup : Text}
variable {p : TryWith.Program}

open TryWith (lex parse check)

def verify (name : String) (v : Text) : Code World Unit :=
  .read fun s =>
    (isolate s (AnnexIteration.read invoke 1 (field name) (.object 1) 1)).bind fun
      | (.normal actual,_) => insist (decide (actual = str v)) (.done ())
      | _ => .blocked "unsuccessful property read"

theorem verify_eq (name : String) (v : Text) (s : World) :
    store (verify name v) s = (guard (TryWith.verifies s name v = true) >>= fun _ => some s) := by
  rw [verify,store_read,store_bind,isolate_eq,AnnexIteration.read_eq,TryWith.verifies]
  cases Objects.get invoke s 1 (field name) (.object 1) 1 with
  | none => rfl
  | some pair =>
    obtain ⟨answer,t⟩ := pair
    cases answer with
    | normal actual =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [store_test]; rfl
    | _ => rfl

theorem verify_iff {text} : Trace (verify x text) s () t ↔ TryWith.Verified s x text ∧ s = t := by
  rw [Trace,store_trace,verify_eq,←TryWith.verifies_iff]
  cases TryWith.verifies s x text with
  | false => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | true => exact ⟨(fun h => ⟨rfl,Option.some.inj h⟩),fun h => congrArg some h.2⟩

def run (p : TryWith.Program) : Code World Unit :=
  (attempt p.first).bind fun _ =>
  (attempt p.second).bind fun _ =>
  (verify "p1" p.nextP1).bind fun _ =>
  (attempt p.third).bind fun _ =>
  (verify "p1" p.thenP1).bind fun _ =>
  (verify "p2" p.thenP2).bind fun _ =>
  (outer p.before p.cleanup).bind fun _ =>
  verify "p1" p.finalP1

theorem after (name : String) (value : Text) (x : Code World Unit) (s : World) :
    store ((verify name value).bind fun _ => x) s =
      (guard (TryWith.verifies s name value = true) >>= fun _ => store x s) := by
  rw [store_then,verify_eq]
  cases TryWith.verifies s name value <;> rfl

theorem run_eq (p : TryWith.Program) :
    store (run p) p.literal.initial = TryWith.run p := by
  rw [run,TryWith.run]
  apply store_after (attempt_eq ..); intro a
  apply store_after (attempt_eq ..); intro b
  rw [after]
  apply continue_eq; intro _
  apply store_after (attempt_eq ..); intro c
  rw [after]
  apply continue_eq; intro _
  rw [after]
  apply continue_eq; intro _
  apply store_after (outer_eq ..); intro t
  rw [verify_eq]; rfl

theorem run_iff : Trace (run p) p.literal.initial () t ↔ TryWith.Executed p t := by
  rw [Trace,store_trace,run_eq,TryWith.executed_iff]

def Observed (p : TryWith.Program) := ∃ t, Trace (run p) p.literal.initial () t

theorem observed_iff : Observed p ↔ TryWith.Observed p :=
  exists_congr fun _ => run_iff

theorem check_iff : check p = true ↔ Observed p :=
  TryWith.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ TryWith.Pass strict src := by
  constructor
  · rintro ⟨m,ts,p,input,parsed,run⟩; exact ⟨m,ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨m,ts,p,input,parsed,run⟩; exact ⟨m,ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  TryWith.replay (pass_iff.mp ok)

theorem no_strict (src) : ¬ Pass true src := fun h => nomatch h.1

end JsProof.Test262.TryWithComposition

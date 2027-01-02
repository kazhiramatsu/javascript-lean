import FlowTryReceiverRun
import Test262TryReceiver

/-!
A sloppy-only caller. All checks are reads of the actual final heap,
with distinct locations for the global property and any same-named
lexical variable. No strict Script is admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryReceiverComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryCatch (World V)
open TryCatchComposition (Statement Handler value value_eq value_iff property property_eq
  write write_eq localBlock local_eq accept accept_eq)
open TryReceiver (Write noBox text flag)
open Values (Text)
variable {s t : World} {p : Script} {w : Write} {v : V} {strict : Bool}

open TryReceiver (expectedWrite lex parse check)

def Confirmed (p : Script) (s : World) : Prop :=
  Trace (property (.object 1) p.first.name) s (expectedWrite p).valueOf s ∧
  match p.src with
  | .localName initial _ _ _ =>
    Trace (value false p.first.name) s (text initial) s ∧
    Trace (value false "res1") s (flag true) s ∧
    Trace (value false "res2") s (flag true) s ∧
    Trace (value false "res3") s (flag true) s
  | _ => Trace (value false "result") s (text p.result) s

theorem property_iff {obj : V} {name} :
    Trace (property obj name) s v s ↔ TryCatch.property s obj name = some v := by
  rw [Trace,trace_iff,property_eq]
  cases TryCatch.property s obj name with
  | none => constructor <;> intro eq <;> cases eq
  | some => rw [Option.map_some,Option.some.injEq,Option.some.injEq,Prod.mk.injEq,and_iff_left rfl]

theorem confirmed_iff : Confirmed p s ↔ TryReceiver.Confirmed p s := by
  unfold Confirmed TryReceiver.Confirmed
  rw [property_iff]
  apply and_congr_right
  intro _
  cases p.src with
  | localName => exact and_congr value_iff (and_congr value_iff (and_congr value_iff value_iff))
  | _ => exact value_iff

def Observed (p : Script) := ∃ t, Trace (run p) p.initial () t ∧ Confirmed p t

theorem observed_iff : Observed p ↔ TryReceiver.Observed p :=
  exists_congr fun _ => and_congr run_iff confirmed_iff

theorem check_iff : check p = true ↔ Observed p :=
  TryReceiver.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ TryReceiver.Pass strict src := by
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
  TryReceiver.replay (pass_iff.mp ok)

theorem no_strict (src) : ¬ Pass true src := fun h => nomatch h.1

end JsProof.Test262.TryReceiverComposition

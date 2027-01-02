import FlowTryIntegerConstruct

/-!
Statement lists share the monotonically increasing receiver IDs and
the full history of successful constructor calls across any split.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryIntegerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryFlowComposition (Block Implements Handles)
open Values (Number Text)
open TryInteger (Effects Fault Guard Call)
variable {s t : World} {x : Number} {bad expected : Bool} {w : TryInteger.Write}
  {u : Effects} {r : TryFlow.Result Fault} {c : Call} {cs ds : List Call}

open TryInteger (lex parse check)
variable {p : TryInteger.Program}

def run (cs : List Call) := Flow.Series.compile construct cs

theorem run_iff : Trace (run cs) s () t ↔ TryInteger.Trace cs s t := by
  induction cs generalizing s with
  | nil =>
    constructor
    · intro path
      change Trace (.done ()) s () t at path
      have eq := (done_iff.mp path).2
      cases eq; exact .nil
    · intro path; cases path; exact done_iff.mpr ⟨rfl,rfl⟩
  | cons c cs ih =>
    change Trace ((construct c).bind fun _ => run cs) s () t ↔ _
    rw [then_iff]
    constructor
    · rintro ⟨u,left,right⟩; exact .more (construct_iff.mp left) (ih.mp right)
    · intro h
      cases h with
      | more left right => exact ⟨_,construct_iff.mpr left,ih.mpr right⟩

theorem append : Trace (run (cs ++ ds)) s () t ↔
    ∃ u, Trace (run cs) s () u ∧ Trace (run ds) u () t :=
  Flow.Series.trace_append

theorem count (path : Trace (run cs) s () t) :
    t.i = s.i + cs.length ∧ t.newest.length = s.newest.length + cs.length :=
  (run_iff.mp path).count

def Observed (p : TryInteger.Program) := ∃ t, Trace (run p.calls) ⟨p.first,[]⟩ () t

theorem observed_iff : Observed p ↔ TryInteger.Observed p := by
  constructor
  · rintro ⟨t,path⟩
    exact ⟨t,run_iff.mp path,(count path).1,(count path).2.trans (Nat.zero_add _)⟩
  · rintro ⟨t,ran,_⟩; exact ⟨t,run_iff.mpr ran⟩

theorem check_iff : check p = true ↔ Observed p :=
  TryInteger.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ TryInteger.Pass strict src := by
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
  TryInteger.replay (pass_iff.mp ok)

end JsProof.Test262.TryIntegerComposition

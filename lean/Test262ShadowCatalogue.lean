import Test262ShadowCatalogueSetup
import Test262ShadowEffects

/-!
Source certificate for the same callable set through direct evaluation
or a returned function. A missing semicolon must have an ASI boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowCatalogue
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open ShadowEval (decode quoted literal)
open ShadowWrap (zeroArrow evaluation)
open ShadowCall (sameHead expected)
open ShadowEffects (lineArrow checkedReturn)

structure Program where
  kind : Text
  via : Bool
  argument : Datum
  product : Datum
  records : List Probe
  observed : List Datum
  deriving Repr, Lean.ToExpr

def terminated : Tokens → Option Tokens
  | ⟨.semi,_⟩::t => some t
  | ⟨.word "const",true⟩::t => some (⟨.word "const",true⟩::t)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (tag,t) ← ShadowGate.init .evaluate ts
  let (body,t) ← evaluation (← take ShadowGate.setupRealm t)
  setup body
  let (via,a,t) ← enteredAs .ordinary (← terminated t)
  let (x,t) ← expected [.word Kind.ordinary.label,.lp,.rp] t
  let (fn,t) ← hidden via .ordinary a t
  let (b,t) ← enter via .arrow t
  let (arg,out,t) ← ShadowEffects.applying Kind.arrow.label t
  let (arrow,t) ← hidden via .arrow b t
  let (c,t) ← enter via .proxied t
  let (before,t) ← usedAt t
  let (y,t) ← expected [.word Kind.proxied.label,.lp,.rp] t
  let (later,t) ← usedAt t
  let (proxy,t) ← hidden via .proxied c t
  let (promise,t) ← rejectedAt via .promise t
  let (generator,[]) ← rejectedAt via .generator t | none
  return ⟨tag,via,arg,out,[fn,arrow,proxy,promise,generator],[x,before,y,later]⟩

def recordFor (via : Bool) : Probe :=
  ⟨.text (ascii "function"),.undef,if via then some (.flag false) else none⟩

def Expected (enabled : Bool) (p : Program) :=
  enabled = true ∧ p.kind = ascii "function" ∧
    p.records = List.replicate 5 (recordFor p.via) ∧
    p.observed = [plain .ordinary,.undef,plain .proxied,returned] ∧
    ShadowEffects.compute .times p.argument (ShadowEffects.asNum 2) = some p.product

instance (enabled : Bool) (p : Program) : Decidable (Expected enabled p) := by
  unfold Expected;infer_instance

def approved (enabled : Bool) (p : Program) := decide (Expected enabled p)

def Observed (enabled : Bool) (p : Program) :=
  Expected enabled p ∧ ShadowBase.Born ShadowBase.realm ShadowBase.fresh ShadowBase.initial ∧
  Built ∧ Changed ∧ (∀ name n, noVisibleX name n) ∧ settledPromise ∧ suspended ∧
  ShadowEffects.Correct .times p.argument (ShadowEffects.asNum 2) p.product ∧
  Calls p.via p.argument p.product

theorem approved_iff : approved enabled p = true ↔ Observed enabled p := by
  rw [approved,decide_eq_true_eq]
  exact ⟨fun h => ⟨h,ShadowBase.created _,built,changed,invisible,no_pending,not_started,
    ShadowEffects.exact_result h.2.2.2.2,calls _ h.2.2.2.2⟩,fun h => h.1⟩

def Pass (helper strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed helper p

theorem verified {raw header body : String} {ts p helper}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved helper p = true) (strict : Bool) :
    Pass helper strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass helper strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved helper p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

end JsProof.Test262.ShadowCatalogue

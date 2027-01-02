import JModelProxyDelegatePair
import JModelProxyDelegateGenerator
import JModelProxyDelegateGetter
import JModelSeries
import Test262ProxyDelegate

/-! The registered file theorem preserves the existing checker exactly.
The strengthened replay additionally observes the accessor on the
actual reflected result, including the two non-array cases. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyDelegated
open Objects (Heap ObjectId Key Outcome)
open Objects.Assign (indexKey lengthKey)
open Objects.Proxies.Forward (Arguments listSite)
open Objects.BoundForward (Call)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open ProxyTransit (V named)
open ProxyCaller (get)
open ProxyCommit (Stage stage)
open Test262.ProxyForward (inert callId targetId contextId arrayProto links outerId otherId)
open Test262.GeneratorMeta (num key unpack repack guarded)
open Test262.ProxyDelegate
variable {h u t : Memory} {i j : ObjectId} {v : V}
  {body : Call State} {self : V} {args : List V}
abbrev Script := Test262.ProxyDelegate.Program

def Evidence (p : Script) :=
  match p.operation with
  | .own _ yes no => OwnBoth yes no p.realm p.expected
  | .bound _ a b _ c => BoundBoth a b c p.realm p.expected
  | .generator _ a => Consumed p.realm a p.expected.length p.expected
  | .construct kind xs ys => Created kind p.realm xs ys p.expected.length p.expected

def Checked (arrays : Bool) (p : Script) :=
  p.arrays = arrays ∧ Arrived p.realm p.method ∧ Evidence p

theorem faithful (p : Script) : Evidence p ↔ p.execute = some p.expected := by
  unfold Evidence Test262.ProxyDelegate.Program.execute
  cases p.operation with
  | own => exact owned
  | bound => exact summed
  | generator => exact consumed
  | construct => exact created

theorem played (arrays : Bool) (p : Script) : Passed arrays p ↔ Checked arrays p :=
  and_congr_right fun _ => and_congr arrived (faithful p).symm

theorem file {W Q R : Type} {sys : Flow.System W Q R} {initial : W}
    {src : String} {strict arrays : Bool} :
    Test262.ProxyDelegate.Pass arrays strict src ↔
      Accepted sys initial lexAll parse strict src (Checked arrays) :=
  Series.file (played arrays)

def inspect (p : Script) : Bool :=
  match p.operation with
  | .construct kind xs ys => inspectCreation kind p.realm xs ys
  | _ => true

def Actual (p : Script) :=
  ∀ kind xs ys, p.operation = .construct kind xs ys →
    ∃ i t, CreatedAt kind p.realm xs ys p.expected.length p.expected i t ∧
      Asserted kind t i

theorem actual {p : Script} (run : Evidence p) : inspect p = true ↔ Actual p := by
  constructor
  · intro inspected kind xs ys op
    rw [Evidence,op] at run
    obtain ⟨i,t,done⟩ := run
    rw [inspect,op] at inspected
    exact ⟨i,t,done,(proofAt done).mp inspected⟩
  · intro all
    unfold inspect
    cases e : p.operation with
    | construct kind xs ys =>
      obtain ⟨i,t,done,getter⟩ := all kind xs ys e
      exact (proofAt done).mpr getter
    | _ => rfl

def Enforced (helpers strict : Bool) (src : String) :=
  ∃ ts p, Test262.LexedWith lexAll strict src ts ∧ parse ts = some p ∧
    Checked helpers p ∧ Actual p

theorem strengthens {helpers strict : Bool} {src : String} (proof : Enforced helpers strict src) :
    Test262.ProxyDelegate.Pass helpers strict src := by
  obtain ⟨ts,p,lex,read,done,_⟩ := proof
  exact ⟨ts,p,lex,read,(played _ _).mpr done⟩

theorem strengthen {src header body : String} {ts : Tokens} {p : Script} {helpers : Bool}
    (bind : src = header ++ body) (comment : Test262.headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (evaluated : verify helpers p = true) (extra : inspect p = true) (strict : Bool) :
    Enforced helpers strict (Test262.script strict src) := by
  have valid := (played _ _).mp (verified evaluated)
  exact ⟨ts,p,Test262.lexedWith lexAll bind comment lex strict,read,valid,
    (actual valid.2.2).mp extra⟩

end JsProof.JSCert.Registered.ProxyDelegated

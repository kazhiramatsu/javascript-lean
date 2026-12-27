import Test262DeleteRedirect
import Test262SuperUnboundRun

/-!
Both modes use the standard receiver-first rule. The additional
counterfactual binds the actual Base message and harness diagnostic.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperUnbound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open Objects.Compound (chain)
open Objects.Compound.Property (Expression)
open CompoundAccess (plain constant)
open CompoundEnv (referenceError referenceMatch)
open DeleteRedirect (derived start reference normal operations errorId Constructed)

def Program.check (p : Program) : Bool :=
  match p.action.run p.text (standard p.text) start with
  | some (.throwValue e,t) => Delete.accepts p.expected (.throwValue e) t
  | _ => false

def Passed (p : Program) : Prop :=
  p.action.run p.text (standard p.text) start = some (.throwValue reference,normal) ∧
  referenceMatch normal reference = true ∧ p.expected = .reference

theorem check_iff {p : Program} : p.check = true ↔ Passed p := by
  rw [Program.check,standard_stops]
  constructor
  · intro ok
    refine ⟨standard_stops _ _,rfl,?_⟩
    cases expected : p.expected with
    | reference => rfl
    | type => rw [expected] at ok;cases ok
  · intro good
    rw [good.2.2];rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩

def check (p : Program) (body reported : String) : Bool :=
  DeleteRedirect.check ⟨.unbound p.text,p.expected⟩ body reported

def Counterfactual (strict : Bool) (effective body reported : String) : Prop :=
  (bytes body).all (fun c => c.toNat ≤ 127) = true ∧
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p ∧
    p.text = GeneratorMeta.ascii body ∧
    p.action.run p.text (standard p.text) start ≠ p.action.run p.text (changed p.text) start ∧
    (∃ t, Constructed p.text t ∧
      p.action.run p.text (changed p.text) start = some (.throwValue (.object errorId),t) ∧
      referenceMatch t (.object errorId) = false) ∧
    reported = DeleteRedirect.mismatch "ReferenceError" "Test262Error"

theorem alternative {src header text : String} {ts : Tokens} {p : Program}
    {body reported : String}
    (bind : src = header ++ text) (comment : headerOK header = true)
    (lex : lexAll text = .ok ts) (read : parse ts = some p)
    (evaluated : p.check = true) (checked : check p body reported = true) (strict : Bool) :
    Counterfactual strict (script strict src) body reported := by
  obtain ⟨shape,ascii,report⟩ := DeleteRedirect.check_shape checked
  injection shape with code _
  injection code with equal
  obtain ⟨t,invoked⟩ := DeleteRedirect.constructed p.text
  exact ⟨ascii,ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp evaluated,
    equal,separate _ _,⟨t,invoked,changed_stops invoked p.action,invoked.not_reference⟩,report⟩

theorem Counterfactual.standard_pass {strict : Bool} {effective body reported : String}
    (ok : Counterfactual strict effective body reported) : Pass strict effective := by
  obtain ⟨_,ts,p,bound,read,ran,_⟩ := ok
  exact ⟨ts,p,bound,read,ran⟩
end JsProof.Test262.SuperUnbound

import Test262EvalResultInner
import Test262PropertyHelper

/-!
Outer expressions evaluate the expected operand after eval. Direct tests use strict equality, including the value in a catch parameter. Indirect tests use the actual SameValue contract. A failure diagnostic cannot be used as a successful check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalResult
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)

inductive Atom where
  | read (name : Slot)
  | number (n : Nat)
  | text (t : Text)
  | boolean (b : Bool)
  | null
  | undef
  deriving DecidableEq, Lean.ToExpr

def Atom.eval (s : State) : Atom → Option V
  | .read name => s.read name
  | .number n => some (num n)
  | .text t => some (.primitive (.text t))
  | .boolean b => some (.primitive (.flag b))
  | .null => some (.primitive .null)
  | .undef => some .undef

inductive Check where
  | guardIf | caught | sameValue (message : Option Text)
  deriving DecidableEq, Lean.ToExpr

def Check.direct : Check → Bool
  | .sameValue _ => false
  | _ => true

def Check.reply : Check → V → Completion
  | .caught => .thrown
  | _ => .normal

def strictEqual : V → V → Bool
  | .primitive a,.primitive b => Harness.strict a b
  | a,b => decide (a = b)

def Check.agrees (k : Check) (actual expected : V) : Bool :=
  if k.direct then strictEqual actual expected else Properties.same actual expected

structure Probe where
  kind : Check
  argument : Atom
  expected : Atom
  deriving Lean.ToExpr

def Probe.strings (p : Probe) :=
  match p.argument with
  | .text _ => true
  | _ => false

def Probe.site (p : Probe) (caller : Bool) : Site := ⟨caller,p.kind.direct⟩

structure Observation where
  check : Check
  argument : V
  actual : V
  expected : V

def extract (k : Check) : Completion → Option V
  | .normal value => if k = .caught then none else some value
  | .thrown value => if k = .caught then some value else none
  | _ => none

theorem extract_iff {k c value} : extract k c = some value ↔ c = k.reply value := by
  cases k <;> cases c <;> simp [extract,Check.reply]

def probe (strings caller : Bool) (p : Probe) (s : State) :
    Option (Observation × State) := do
  let arg ← p.argument.eval s
  let (c,t) ← perform engine strings (p.site caller) arg s
  let actual ← extract p.kind c
  let expected ← p.expected.eval t
  guard (p.kind.agrees actual expected = true)
  pure (⟨p.kind,arg,actual,expected⟩,t)

structure Probed (strings caller : Bool) (p : Probe) (s : State) (o : Observation) (t : State) : Prop where
  kind : o.check = p.kind
  value : p.argument.eval s = some o.argument
  evaluation : Performs engine strings (p.site caller) o.argument s (p.kind.reply o.actual) t
  expected : p.expected.eval t = some o.expected
  equivalent : p.kind.agrees o.actual o.expected = true

variable {strings caller : Bool} {p : Probe} {s t : State} {o : Observation}

theorem probe_iff : probe strings caller p s = some (o,t) ↔ Probed strings caller p s o t := by
  constructor
  · intro ok
    obtain ⟨arg,read,ok⟩ := unpack ok
    obtain ⟨⟨c,u⟩,ran,ok⟩ := unpack ok
    obtain ⟨v,got,ok⟩ := unpack ok
    obtain ⟨expected,watched,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    rw [extract_iff.mp got] at ran
    cases ok
    exact ⟨rfl,read,perform_iff.mp ran,watched,ScopeEval.allowed same⟩
  · rintro ⟨kind,read,ran,watched,same⟩
    obtain ⟨k,arg,v,w⟩ := o
    dsimp only at kind
    subst k
    exact repack read (repack (perform_iff.mpr ran)
      (repack (extract_iff.mpr rfl) (repack watched
        (repack (show _ = some () by simp [guard,same]) rfl))))

theorem Probed.identity (ok : Probed strings caller p s o t) (skip : asText o.argument = none) :
    o.actual = o.argument ∧ t = s := by
  obtain ⟨result,after⟩ := deterministic ok.evaluation (.identity skip)
  refine ⟨?_,after⟩
  cases k : p.kind <;> rw [k] at result
  · exact Completion.normal.inj result
  · cases result
  · exact Completion.normal.inj result

theorem Probed.indirect (ok : Probed strings caller p s o t) (indirect : p.kind.direct = false) :
    o.actual = o.expected := by
  have result := ok.equivalent
  rw [Check.agrees,indirect] at result
  exact (Properties.same_iff _ _).mp result

theorem Probed.nested (ok : Probed strings caller p s o t) (input : asText o.argument = some text) :
    strings = true ∧ ∃ body c, AnnexConflict.Decoded Inner.read [text] body ∧
      evaluate p.kind.direct (p.site caller).strictCaller body s = some (c,t) ∧
      transfer c = p.kind.reply o.actual := by
  have h := perform_iff.mpr ok.evaluation
  rw [perform,input] at h
  obtain ⟨_,allowed,h⟩ := unpack h
  obtain ⟨q,parsed,h⟩ := unpack h
  obtain ⟨body,shape,checked⟩ := Inner.decoded parsed
  subst q
  obtain ⟨⟨c,u⟩,ran,h⟩ := unpack h
  have reply := Option.some.inj h
  obtain ⟨out,post⟩ := Prod.mk.inj reply
  subst u
  rw [Site.strict,Bool.or_false] at ran
  exact ⟨ScopeEval.allowed allowed,body,c,checked,ran,out⟩

end JsProof.Test262.EvalResult

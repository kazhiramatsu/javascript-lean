import Test262HarnessProbeExperiment

/-!
The only visible error observation in the six standalone helpers is
the Test262Error constructor. Its message is projected away. The object
and catch heaps are disjoint. The handler has to run and write the global
flag. Numeric postconditions compare small positive integers by SameValue.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessProbe
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (lex Read)

inductive Ending where
  | done
  | read (n : Nat)
  | caught
  deriving Lean.ToExpr

structure Program where
  target : Base
  attr : Attribute
  expected : Bool
  ending : Ending
  deriving Lean.ToExpr

def protectedFailure (strict : Bool) (message : Text) : Option TryCatch.World := do
  let s ← HarnessSelf.declare strict "threw" (flag false) HarnessSelf.initial
  let (.normal _,t) ← TryFlow.run .undef (HarnessSelf.failWith message)
    (some (HarnessSelf.handler strict false)) none s | none
  guard (decide ((← TryCatch.fetch strict "threw" t) = flag true))
  return t

def Caught (strict : Bool) (message : Text) (t : TryCatch.World) : Prop :=
  ∃ s v, HarnessSelf.declare strict "threw" (flag false) HarnessSelf.initial = some s ∧
    TryFlow.Execution .undef (HarnessSelf.failWith message)
      (some (HarnessSelf.handler strict false)) none s (.normal v,t) ∧
    TryCatch.fetch strict "threw" t = some (flag true)

theorem caught_sound {strict message u} (ok : protectedFailure strict message = some u) :
    Caught strict message u := by
  unfold protectedFailure at ok
  obtain ⟨start,markInit,res⟩ := unpack ok
  obtain ⟨⟨r,t⟩,ran,rest⟩ := unpack res
  cases r <;> try cases rest
  obtain ⟨mark,hit,finish⟩ := unpack rest
  obtain ⟨_,yes,eq⟩ := unpack finish
  have set := of_decide_eq_true (guarded yes)
  subst mark
  cases eq
  exact ⟨start,_,markInit,TryFlow.run_iff.mp ran,hit⟩

def readNumber (t : Frame) (n : Nat) : Bool :=
  match DescriptorScripts.readKey t.h t.id t.name with
  | some (v,_) => Test262.Properties.same v (.primitive (.number (.ofNat n)))
  | _ => false

def accepted (strict : Bool) (t : Frame) : Ending → ResultKind → Bool
  | .caught,.mismatch | .caught,.failedTrial => (protectedFailure strict []).isSome
  | .read n,.returned => readNumber t n
  | .done,.returned => true
  | _,_ => false

def check (strict : Bool) (p : Program) : Bool :=
  match p.target.init with
  | none => false
  | some s =>
    match probe s p.attr p.expected with
    | none => false
    | some (out,h) => accepted strict {s with h} p.ending out

def Observed (strict : Bool) (t : Frame) : Ending → ResultKind → Prop
  | .caught,.mismatch | .caught,.failedTrial => ∃ u, Caught strict [] u
  | .read n,.returned => ∃ x h, DescriptorScripts.readKey t.h t.id t.name = some (x,h) ∧
      Test262.Properties.same x (.primitive (.number (.ofNat n))) = true
  | .done,.returned => True
  | _,_ => False

theorem observed {strict t ending r} (ok : accepted strict t ending r = true) :
    Observed strict t ending r := by
  have caught (yes : (protectedFailure strict []).isSome = true) : ∃ u, Caught strict [] u := by
    cases e : protectedFailure strict [] with
    | none => rw [e] at yes; cases yes
    | some u => exact ⟨u,caught_sound e⟩
  cases ending <;> cases r <;> first | exact True.intro | exact caught ok | (solve | cases ok) | skip
  rw [accepted,readNumber] at ok
  split at ok
  · exact ⟨_,_,by assumption,ok⟩
  · cases ok

def Runs (strict : Bool) (p : Program) :=
  ∃ s out h, p.target.init = some s ∧ probe s p.attr p.expected = some (out,h) ∧
    Observed strict {s with h} p.ending out

def approved (p : Program) := check false p && check true p

theorem sound {p} (ok : approved p = true) (strict : Bool) : Runs strict p := by
  have yes : check strict p = true := by
    rw [approved,Bool.and_eq_true] at ok
    cases strict
    · exact ok.1
    · exact ok.2
  unfold check at yes
  split at yes
  · cases yes
  · split at yes
    · cases yes
    · exact ⟨_,_,_,by assumption,by assumption,observed yes⟩

end JsProof.Test262.HarnessProbe

import Test262EvalGlobalInstall

/-!
The pinned helper reads values, enumerates properties, tries and undoes a write, then attempts deletion without restoration. An explicit value of undefined still requires a value check. The duplicate-function tests do not execute this helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalGlobal
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)
open AnnexEval (State Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)

def attributes (fields : Attributes) (v : Option V) : Object :=
  let o := match v with
    | none => DescriptorScripts.normalObject
    | some x => DescriptorScripts.normalObject.put (key "value") (.fresh x)
  let a := o.put (key "writable") (.fresh (.primitive (.flag fields.writable)))
  let b := a.put (key "enumerable") (.fresh (.primitive (.flag fields.enumerable)))
  b.put (key "configurable") (.fresh (.primitive (.flag fields.configurable)))

def surviving (d : Descriptor) := if d.configurable then none else some d

def probe (s : State) (x : String) (fields : Attributes) (expected : Option V) : Option State := do
  let d ← s.globals.own (key x)
  let h ← DescriptorScripts.verifyPresent (view s) globalId (key x) d (attributes fields expected) false
  let t ← project s h
  guard (t.globals.own (key x) = surviving d)
  pure t

structure Probed (s : State) (x : String) (fields : Attributes) (expected : Option V)
    (t : State) (d : Descriptor) (h : DescriptorScripts.Store) : Prop where
  prior : s.globals.own (key x) = some d
  executed : DescriptorScripts.verifyPresent (view s) globalId (key x) d
    (attributes fields expected) false = some h
  preserved : Projection s h t
  after : t.globals.own (key x) = surviving d

theorem probe_iff {s x fields expected t} : probe s x fields expected = some t ↔
    ∃ d h, Probed s x fields expected t d h := by
  constructor
  · intro ok
    obtain ⟨d,before,ok⟩ := unpack ok
    obtain ⟨h,executed,ok⟩ := unpack ok
    obtain ⟨_,post,ok⟩ := unpack ok
    obtain ⟨_,after,ok⟩ := unpack ok
    cases ok
    exact ⟨d,h,before,executed,project_iff.mp post,allowed after⟩
  · rintro ⟨d,h,w⟩
    exact repack w.prior (repack w.executed (repack (project_iff.mpr w.preserved)
      (repack (permit w.after) rfl)))

theorem Probed.deleted {s x a expected t d h} (w : Probed s x a expected t d h)
    (yes : d.configurable = true) : t.globals.own (key x) = none := by
  rw [w.after,surviving,ite_eq_left yes]

theorem Probed.fixed {s x a expected t d h} (w : Probed s x a expected t d h)
    (no : d.configurable = false) : t.globals.own (key x) = some d := by
  rw [w.after,surviving,no]
  rfl

def scalar : Option Nat → V
  | none => .undef
  | some n => num n

def verify (s : State) : Claim → Option State
  | .binding value _ a => probe s "x" a (some (scalar value))
  | .single _ a => probe s "f" a none
  | .duplicate .. => some s

def Validated (s : State) (q : Claim) (t : State) :=
  match q with
  | .binding value _ a => ∃ d h, Probed s "x" a (some (scalar value)) t d h
  | .single _ a => ∃ d h, Probed s "f" a none t d h
  | .duplicate .. => s = t

theorem verify_iff {s q t} : verify s q = some t ↔ Validated s q t := by
  cases q with
  | binding | single => exact probe_iff
  | duplicate => exact ⟨Option.some.inj,congrArg some⟩

theorem Validated.frame {s q t} (w : Validated s q t) : t = {s with globals := t.globals} := by
  cases q with
  | binding | single =>
    obtain ⟨_,_,probe⟩ := w
    exact probe.preserved.frame
  | duplicate =>
    change s = t at w
    rw [w]

def Checks (s : State) (v : V) : Claim → Prop
  | .binding _ initial _ => v = scalar initial
  | .single n _ =>
    AnnexEval.evaluate s v .functionType = some (str "function") ∧
    AnnexEval.invoke s v = some (num n)
  | .duplicate a b =>
    AnnexEval.invoke s v = some (.primitive (.text a)) ∧
    AnnexEval.own s.globals "f" = some v ∧
    AnnexEval.invoke s v = some (.primitive (.text b))

def checks (s : State) (v : V) : Claim → Bool
  | .binding _ initial _ => decide (v = scalar initial)
  | .single n _ =>
    decide (AnnexEval.evaluate s v .functionType = some (str "function")) &&
    decide (AnnexEval.invoke s v = some (num n))
  | .duplicate a b =>
    decide (AnnexEval.invoke s v = some (.primitive (.text a))) &&
    (decide (AnnexEval.own s.globals "f" = some v) &&
    decide (AnnexEval.invoke s v = some (.primitive (.text b))))

theorem checks_iff {s v q} : checks s v q = true ↔ Checks s v q := by
  cases q <;> simp only [checks,Checks,Bool.and_eq_true,decide_eq_true_eq]

theorem duplicate_agree {s v a b} (ok : Checks s v (.duplicate a b)) : a = b := by
  have eq := Option.some.inj (ok.1.symm.trans ok.2.2)
  cases eq
  rfl

end JsProof.Test262.EvalGlobal

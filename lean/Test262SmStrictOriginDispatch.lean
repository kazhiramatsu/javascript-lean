import Test262SmStrictOriginRead

/-!
Direct calls inherit the caller mode. Alias calls enter the global mode. Dynamic construction parses a bracketed body independently, with no execution of that body. The proof tracks syntax failures separately from unsupported text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictOrigin
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmStrictSyntax (Probe Request Row Shape Oracle analyze decoded_iff block)
open SmStrictLegacy (Sequence Admissible)
open EvalResult (Site)


def Octal.invalid (o : Octal) (parent : Bool) := o.body.invalid parent

theorem legacy (o : Octal) (parent : Bool) :
    o.invalid parent = (parent || o.own) := by
  obtain ⟨own,n⟩ := o
  cases parent <;> cases own <;> rfl

theorem valid_iff (o : Octal) (parent : Bool) :
    o.invalid parent = false ↔ Admissible (o.body.mode parent) o.body := by
  rw [Octal.invalid,SmStrictLegacy.Sequence.invalid,Bool.not_eq_false',SmStrictLegacy.legal_iff]

def Invocation.inherits (i : Invocation) := i.route.parent i.fromMode

theorem policy (s : Text) (o : Octal) (m : Bool) :
    o.invalid (Invocation.mk m (.eval true) s).inherits = (m || o.own) ∧
    o.invalid (Invocation.mk m (.eval false) s).inherits = o.own ∧
    o.invalid (Invocation.mk m .create s).inherits = o.own := by
  rw [legacy,legacy,legacy]
  exact ⟨rfl,rfl,rfl⟩

def engine (direct parent : Bool) : EvalResult.Engine Octal Unit where
  parse s := do
    let o ← recognize (.eval direct) s
    pure (if o.invalid parent then .syntaxError else .body o.own o)
  eval _ _ o _ := some (.normal (num o.value),())

def completion (o : Octal) (parent : Bool) : EvalResult.Completion :=
  if o.invalid parent then .syntaxError else .normal (num o.value)

theorem evaluated {m d s o} (ok : Recognized (.eval d) s o) :
    let site : Site := ⟨m,d⟩
    EvalResult.Performs (engine d site.strictCaller) true site (.primitive (.text s)) ()
      (completion o site.strictCaller) () := by
  intro site
  let e := engine d site.strictCaller
  have read : e.parse s = some
      (if o.invalid site.strictCaller then .syntaxError else .body o.own o) :=
    repack (recognized_iff.mpr ok) rfl
  unfold completion
  cases bad : o.invalid site.strictCaller with
  | true =>
    rw [bad] at read
    exact .invalid (text:=s) rfl rfl read
  | false =>
    rw [bad] at read
    exact .complete (text:=s) (c:=.normal (num o.value)) rfl rfl read rfl

theorem denied (s : Text) (m d : Bool) :
    EvalResult.perform (engine d (Site.mk m d).strictCaller) false ⟨m,d⟩
      (.primitive (.text s)) () = none := rfl

inductive Dispatch : Invocation → Octal → Prop where
  | eval {m d s o} :
    EvalResult.Performs (engine d (Site.mk m d).strictCaller) true ⟨m,d⟩
      (.primitive (.text s)) () (completion o (Site.mk m d).strictCaller) () →
    Dispatch ⟨m,.eval d,s⟩ o
  | construct {m s o} :
    DynamicFunction.Prepared SmStrictSyntax.identity SmStrictSyntax.identity ()
      [s] (.ok ⟨[],s⟩,()) →
    SmStrictLegacy.Decoded (block s) o.body →
    Dispatch ⟨m,.create,s⟩ o

theorem dispatched {i : Invocation} {o} (ok : Recognized i.route i.source o) :
    Dispatch i o := by
  obtain ⟨m,v,s⟩ := i
  cases v with
  | eval d => exact .eval (evaluated ok)
  | create => exact .construct (SmStrictSyntax.prepared s) ok.spelling

def expects : Probe → Option Bool
  | .normally => some false
  | .raised => some true
  | _ => none

theorem detects {p d} (hit : expects p = some d) : p.detects = d := by
  cases p <;> cases hit <;> rfl

def oracle : Oracle := fun q => do
  let d ← expects q.test
  let i ← analyze read q.code
  let o ← recognize i.route i.source
  pure (o.invalid i.inherits == d)

def Checked (q : Request) :=
  ∃ d i o, expects q.test = some d ∧ q.test.detects = d ∧
    SmStrictSyntax.Decoded read q.code i ∧ Recognized i.route i.source o ∧
    Dispatch i o ∧ (Admissible (o.body.mode i.inherits) o.body ↔ d = false)

theorem correct (q : Request) : oracle q = some true ↔ Checked q := by
  constructor
  · intro ok
    obtain ⟨d,test,ok⟩ := unpack ok
    obtain ⟨i,r,ok⟩ := unpack ok
    obtain ⟨o,a,ok⟩ := unpack ok
    have seen := recognized_iff.mp a
    have eq := SmStrictSyntax.bool_iff.mp ok
    exact ⟨d,i,o,test,detects test,decoded_iff.mp r,seen,dispatched seen,
      by rw [← valid_iff,eq]⟩
  · rintro ⟨d,i,o,test,_,r,a,_,h⟩
    rw [← valid_iff] at h
    have eq : o.invalid i.inherits = d := by
      cases d <;> cases u : o.invalid i.inherits <;> rw [u] at h <;>
        first | rfl | exact Bool.noConfusion (h.mp rfl) | exact Bool.noConfusion (h.mpr rfl)
    exact repack test (repack (decoded_iff.mpr r)
      (repack (recognized_iff.mpr a) (SmStrictSyntax.bool_iff.mpr eq)))

end JsProof.Test262.SmStrictOrigin

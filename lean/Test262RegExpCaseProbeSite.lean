import ObjectRegExpLegacyCase
import Test262RegExpFoldEdgeReader
import Test262RegExpUnicodeExec

/-! Specialize the matcher on the one input unit. Calling test uses
ordinary method lookup and dispatches exec in the correct alphabet.
Capture and its greedy repetition are part of the executed code. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpCaseProbe
open Objects
open Values (Text)
open Objects.RegExpFold (Enclosure)
open TypedArrayBrands (Tokens Reader)
open RegExpLegacyCase (Mode accepts Canonicalized)
open RegExpSimple (Edition compiled)
open RegExpCursor (initial create Context Method)
open RegExpSteps (ops)
open StringScripts (World)
open RegExpUnicodeExec (primitive)

def flags : Text → Option Mode
  | [] => some ⟨false,false⟩
  | [105] => some ⟨false,true⟩
  | [117] => some ⟨true,false⟩
  | [117,105] | [105,117] => some ⟨true,true⟩
  | _ => none

def shape (cls : RegExpCore.Class) : Enclosure → RegExpCore.Pattern
  | .plain => .one cls
  | .capture => .group 1 (.one cls)
  | .repeated => .times 1 none true (.group 1 (.one cls))

structure Site where
  enclosure : Enclosure
  spelling : Text
  source : Nat
  subject : Nat
  expected : Bool
  deriving Lean.ToExpr

def Site.accepted (p : Site) :=
  decide (p.source < 0xA000 ∧ p.subject < 0xA000) && (flags p.spelling).isSome

def Site.part (p : Site) (e : Edition) (m : Mode) :=
  compiled (accepts e m p.source) [p.subject]

def Site.code (p : Site) (e : Edition) (m : Mode) : RegExpCore.Code :=
  ⟨shape (p.part e m) p.enclosure,p.enclosure.count,false,false,false⟩

theorem mapped (p : Site) (e : Edition) (m : Mode) :
    (p.part e m).accepts false p.subject = true ↔
      ∃ u, Canonicalized e m p.source u ∧ Canonicalized e m p.subject u := by
  rw [Site.part,RegExpSimple.represented _ (List.Mem.head _)]
  exact RegExpLegacyCase.accepts_iff

def library (c : Context) (m : Mode) :=
  if m.unicode then RegExpUnicode.dispatch ops c.slots StringMatchIterator.builtinExec
  else c.library

def run (p : Site) (e : Edition) (m : Mode) :=
  let (c,h) := create ⟨p.code e m,p.spelling⟩ initial
  RegExpUnit.test (library c m) h (.object c.id) (primitive [p.subject])

def success (p : Site) (e : Edition) (m : Mode) :=
  match run p e m with
  | some (.normal b,_) => decide (b = p.expected)
  | _ => false

def checkAt (p : Site) (m : Mode) := success p .v16 m && success p .v17 m

def Site.check (p : Site) := p.accepted && (flags p.spelling).any (checkAt p)

def Entered (p : Site) (e : Edition) (m : Mode) :=
  let (c,h) := create ⟨p.code e m,p.spelling⟩ initial
  let op := library c m
  initial.node c.id = none ∧ h.node c.id = some StringFlags.literal ∧
    c.code = p.code e m ∧ (Method.test.lookup c.id).Read h ∧
    ((p.part e m).accepts false p.subject = true ↔
      ∃ u, Canonicalized e m p.source u ∧ Canonicalized e m p.subject u) ∧
    ∃ t : World, Outcome.Follows
      (Strings.Coerced op.strings h (primitive [p.subject]) .string op.strings.codec.asText)
      (fun text u => Outcome.Follows (RegExpExec.Executes op u c.id text)
        (fun a w result => (Completion.normal a.isSome,w) = result))
      (.normal p.expected,t)

theorem entered (ok : success p e m = true) : Entered p e m := by
  let lit : RegExpSyntax.Literal := ⟨p.code e m,p.spelling⟩
  obtain ⟨fresh,node,eq⟩ := RegExpCursor.allocated lit initial
  refine ⟨fresh,node,eq,RegExpCursor.lookup lit .test,mapped p e m,?_⟩
  unfold success at ok
  split at ok
  next b t hit =>
    have eq := of_decide_eq_true ok
    subst b
    exact ⟨t,RegExpUnit.test_iff.mp hit⟩
  next => cases ok

def Site.Passed (p : Site) :=
  (p.source < 0xA000 ∧ p.subject < 0xA000) ∧
  ∃ m, flags p.spelling = some m ∧ ∀ e, Entered p e m

theorem checked (ok : Site.check p = true) : p.Passed := by
  obtain ⟨checks,actual⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp checks).1,?_⟩
  cases mode : flags p.spelling with
  | none => rw [mode] at actual;cases actual
  | some m =>
    rw [mode] at actual
    obtain ⟨v16,v17⟩ := Bool.and_eq_true_iff.mp actual
    refine ⟨m,rfl,?_⟩
    intro e
    cases e with
    | v16 => exact entered v16
    | v17 => exact entered v17

end JsProof.Test262.RegExpCaseProbe

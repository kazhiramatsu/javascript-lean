import FlowLexicalCaptureRun
import Test262LexicalCaptureCheck

/-!
Each assertion calls its operand first and checks SameValue only on a
normal return. A failed assertion suppresses the remaining callbacks.
The optional third assertion reads the global binding directly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalCaptureComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf.Lexical (Memory Local Atom Answer globals)
open LexicalCapture (Report before capture alter)
variable {h t u : Memory} {source : LexicalCapture.Input} {v : Atom} {r : Report}
open LexicalCapture (matchesEnd innerName check heap noCall)
open GeneratorMeta (key)
open LexicalShadow (accepted)
variable {p : LexicalCapture.Program}


def verify (read : Code Memory Answer) (expected : Atom) : Code Memory Unit :=
  read.bind fun actual => insist (accepted (some actual) expected) (.done ())

theorem verify_iff {read : Code Memory Answer} :
    Trace (verify read v) h () t ↔ Trace read h (.normal v) t := by
  rw [verify,bind_iff]
  constructor
  · rintro ⟨actual,w,hit,check⟩
    cases val : accepted (some actual) v with
    | false =>
      rw [Trace,trace_iff,insist,val,ite_eq_right Bool.false_ne_true] at check; cases check
    | true =>
      rw [insist,ite_eq_left val] at check
      cases (done_iff.mp check).2
      cases Option.some.inj (LexicalShadow.accepted_iff.mp val)
      exact hit
  · intro h
    refine ⟨_,_,h,?_⟩
    rw [insist,ite_eq_left (LexicalShadow.accepted_iff.mpr rfl)]
    exact done_iff.mpr ⟨rfl,rfl⟩

def last (kind : LexicalCapture.Kind) (final : Option Atom) : Code Memory Unit :=
  match kind,final with
  | .shared,some wanted => verify (LexicalMemory.load globals) wanted
  | .shared,none => .blocked "missing global assertion"
  | _,none => .done ()
  | _,some _ => .blocked "unexpected global assertion"

theorem last_iff {kind : LexicalCapture.Kind} {final : Option Atom} :
    Trace (last kind final) r.final () t ↔
      matchesEnd r kind final = true ∧ r.final = t := by
  cases kind <;> cases final
  all_goals first
    | exact done_iff.trans (and_congr ⟨fun _ => rfl,fun _ => rfl⟩ Iff.rfl)
    | rw [last,verify_iff,LexicalMemory.load_iff,matchesEnd,LexicalShadow.accepted_iff]
    | rw [Trace,trace_iff]; exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩

def checks (p : LexicalCapture.Program) (r : Report) : Code Memory Unit :=
  (verify (first r) p.expected.first).bind fun _ =>
  (verify (LexicalMemory.invoke r.inner) p.expected.second).bind fun _ =>
  last p.input.kind p.final

theorem checks_iff :
    Trace (checks p r) r.final () t ↔
      LexicalShadow.compare (LexicalCapture.readFirst r) (r.inner.invoke r.final) p.expected = true ∧
      matchesEnd r p.input.kind p.final = true ∧ r.final = t := by
  rw [checks,then_iff,LexicalShadow.compare_iff]
  constructor
  · rintro ⟨u,one,tail⟩
    obtain ⟨x,rfl⟩ := first_iff.mp (verify_iff.mp one)
    obtain ⟨u,two,done⟩ := then_iff.mp tail
    obtain ⟨y,rfl⟩ := LexicalMemory.invoke_iff.mp (verify_iff.mp two)
    exact ⟨⟨x,y⟩,last_iff.mp done⟩
  · rintro ⟨⟨x,y⟩,last⟩
    exact ⟨_,verify_iff.mpr (first_iff.mpr ⟨x,rfl⟩),
      then_iff.mpr ⟨_,verify_iff.mpr (LexicalMemory.invoke_iff.mpr ⟨y,rfl⟩),last_iff.mpr last⟩⟩

def execute (p : LexicalCapture.Program) := (run p.input).bind (checks p)

theorem execute_iff : Trace (execute p) h () t ↔
    LexicalCapture.confirms p h = true ∧ (LexicalCapture.run p.input h).final = t := by
  rw [execute,bind_iff,LexicalCapture.confirms]
  dsimp only
  rw [Bool.and_eq_true,and_assoc]
  constructor
  · rintro ⟨r,u,ran,checks⟩
    obtain ⟨rfl,rfl⟩ := run_iff.mp ran
    exact checks_iff.mp checks
  · intro ok
    exact ⟨_,_,run_iff.mpr ⟨rfl,rfl⟩,checks_iff.mpr ok⟩

end JsProof.Test262.LexicalCaptureComposition

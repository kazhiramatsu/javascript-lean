import FlowClassPrivateSharedRun
import Test262ClassPrivateShared
import FlowRun

/-! VM execution of the complete parsed script and its decomposition at
    the common class and both receiver boundaries. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateShared.SharedFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open ClassPrivateMembers (Observed)
open ClassPrivateMembers.MemberFlow (visible visible_iff publicRead public_iff)
open Flow (Runs)
open Flow.ObjectEffect (normal normal_iff)

variable {s : Script} {p : Program} {strict : Bool} {t u : World}

def Evaluates {α : Type} (op : ProgramStep α) (start : World) (a : α) (final : World) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start op start) (Flow.VM.start (.done a) final)

theorem cut : Evaluates (repeated s) Classes.empty () t ↔
    ∃ site h i first j second,
      Evaluates (build s.design) Classes.empty site h ∧
      Evaluates (create s site) h i first ∧ Evaluates (create s site) first j second ∧
      Evaluates (compareBoth s site i j) second () second ∧
      Evaluates (measure false site i s.body s.outside) second () t := by
  rw [Evaluates,Flow.VM.execution_iff,repeated_iff]
  constructor
  · rintro ⟨_,_,_,_,_,_,built,left,right,compared,last⟩
    exact ⟨_,_,_,_,_,_,Flow.VM.execution_iff.mpr (build_iff.mpr built),
      Flow.VM.execution_iff.mpr (create_iff.mpr left),Flow.VM.execution_iff.mpr (create_iff.mpr right),
      Flow.VM.execution_iff.mpr ((compare_iff ..).mpr ⟨compared,rfl⟩),
      Flow.VM.execution_iff.mpr (measure_iff.mpr last)⟩
  · rintro ⟨_,_,_,_,_,_,built,left,right,compared,last⟩
    exact ⟨_,_,_,_,_,_,build_iff.mp (Flow.VM.execution_iff.mp built),
      create_iff.mp (Flow.VM.execution_iff.mp left),create_iff.mp (Flow.VM.execution_iff.mp right),
      ((compare_iff ..).mp (Flow.VM.execution_iff.mp compared)).1,
      measure_iff.mp (Flow.VM.execution_iff.mp last)⟩

theorem shared {site i j h} (seen : Evaluates (compareBoth s site i j) h () h)
    (last : Evaluates (measure false site i s.body s.outside) h () t) :
    i ≠ j ∧ Classes.findSlot t (site.addr i) = some (.method site.fn) ∧
    Classes.findSlot t (site.addr j) = some (.method site.fn) ∧
    ∀ call, Get (dispatch call) h i (key "ref") (.object i) h.nodes.length
        (.normal (.object site.fn),h) ∧
      Get (dispatch call) h j (key "ref") (.object j) h.nodes.length (.normal (.object site.fn),h) := by
  obtain ⟨ne,_,_,_,_,_,a,b,first,second⟩ :=
    ((compare_iff ..).mp (Flow.VM.execution_iff.mp seen)).1
  have kept := (measure_iff.mp (Flow.VM.execution_iff.mp last)).kept
  exact ⟨ne,(kept _).trans a.method,(kept _).trans b.method,
    fun call => ⟨first.get call,second.get call⟩⟩

def compile (p : Program) : ProgramStep Unit :=
  match p.subject with
  | .title stat kind want => title stat kind want
  | .two s => repeated s

def Execution (p : Program) (t : World) := Evaluates (compile p) Classes.empty () t

theorem execution_iff : Execution p t ↔ Passed strict p t := by
  rw [Execution,Evaluates,Flow.VM.execution_iff,compile,Passed]
  cases p.subject
  · exact title_iff
  · exact repeated_iff

theorem unique (one : Execution p t) (two : Execution p u) : t = u :=
  ((Flow.VM.execution_iff.mp one).deterministic (Flow.VM.execution_iff.mp two)).2

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Execution p h

theorem pass_iff {effective} : Pass strict effective ↔ ClassPrivateShared.Pass strict effective := by
  constructor
  · rintro ⟨_,_,_,lex,parsed,ran⟩
    exact ⟨_,_,_,lex,parsed,execution_iff.mp ran⟩
  · rintro ⟨_,_,_,lex,parsed,ok⟩
    exact ⟨_,_,_,lex,parsed,execution_iff.mpr ok⟩


end JsProof.Test262.ClassPrivateShared.SharedFlow

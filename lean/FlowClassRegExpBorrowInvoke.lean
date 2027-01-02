import FlowClassRegExpBorrowStart
import FlowClassRegExpReceiver
import FlowClassRegExpCall

/-! Match only a TypeError. In particular, a getter throwing another
    exception cannot pass this assertion as a brand mismatch. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpBorrow.BorrowFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch machine expectTrue Confirms)
open Values (Datum Text)
open StringScripts (World proto getter)
open StringScripts.StringFlow (Code V basic basic_effect object allocate fire fires)
open RegExpMatch.AccessFlow (path path_effect resolves assign assign_effect assigned)
open RegExpCursor (Method)

open Flow.PatternProtocol (execValue execValue_iff testValue testValue_iff install installed)
open RegExpCursor.CursorFlow (methods models)
open RegExpSteps (ops)
open StringMatchIterator (builtinExec)

def trap {A : Type} (x : Code (Objects.Completion A)) : Code Unit :=
  x.bind fun
    | .typeError => .done ()
    | _ => .blocked "expected TypeError"

theorem trap_iff {A : Type} {x : Code (Objects.Completion A)} {s t} :
    Runs machine (trap x) s () t ↔ Runs machine x s .typeError t := by
  rw [trap,Runs.bind_iff]
  constructor
  · rintro ⟨status,u,first,done⟩
    cases status <;> cases done
    exact first
  exact fun hit => ⟨_,_,hit,.done⟩

def attempt (v : V) (s : Text) : Method → Code Unit
  | .exec => trap (execValue methods ops empty v (.primitive (.text s)))
  | .test => trap (testValue (Flow.PatternProtocol.install methods ops empty builtinExec)
      library v (.primitive (.text s)))

theorem attempt_iff {v s m h t} :
    Runs machine (attempt v s m) h () t ↔ Rejected m h v s t := by
  cases m with
  | exec => exact trap_iff.trans (execValue_iff models empty v (.primitive (.text s)))
  | test =>
    exact trap_iff.trans (testValue_iff
      (Flow.PatternProtocol.installed models empty builtinExec) v (.primitive (.text s)))

theorem native_exec (v s h) : Runs machine (attempt v s .exec) h () h :=
  attempt_iff.mpr (exec_rejects h v _)

theorem primitive_test (d s h) : Runs machine (attempt (.primitive d) s .test) h () h :=
  attempt_iff.mpr (test_primitive h d _)

end JsProof.Test262.RegExpBorrow.BorrowFlow

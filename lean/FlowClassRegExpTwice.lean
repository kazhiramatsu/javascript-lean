import FlowClassRegExpAllocate
import Test262RegExpCompare

/-! Saved operands reuse their original identity. Fresh operand
    expressions run in the state left by their own member lookup. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompare.TwiceFlow
open Flow (Runs)
open Flow.Linear (effect sequence fetch machine expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open RegExpOperand (Operand)
open RegExpCursor (Context Invoked)
open RegExpCursor.CursorFlow (member member_iff evaluate evaluate_effect launch launched Trace)

def store : Option Operand → Code (Option V)
  | none => .done none
  | some arg => (evaluate arg).bind fun x => .done (some x)

theorem store_effect (arg h) : effect (store arg) h = hold h arg := by
  cases arg with
  | none => rfl
  | some arg =>
    rw [store,hold,sequence,evaluate_effect]
    cases arg.eval h with
    | none => rfl
    | some entry => cases entry; rfl

def argument (saved : Option V) : Use → Code V
  | .saved => fetch saved .done
  | .operand arg => evaluate arg

theorem argument_effect (saved a h) : effect (argument saved a) h = Use.eval saved a h := by
  cases a with
  | saved => cases saved <;> rfl
  | operand => exact evaluate_effect ..

def tested (c : Context) (v : Option V) (a : Use) : Code Bool :=
  (member c .test (argument v a)).bind fun
    | .normal (.primitive (.flag yes)) => .done yes
    | _ => .blocked "expected a boolean test result"

theorem tested_iff {c v a h yes t} :
    Runs machine (tested c v a) h yes t ↔
      Invoked c .test h (a.eval v) (.normal (.primitive (.flag yes)),t) := by
  rw [tested,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,ran,last⟩
    have first := (member_iff (argument_effect v a)).mp ran
    rcases out with ⟨(_|_|_)⟩|_|_ <;> try cases last
    rename_i d
    cases d <;> cases last
    exact first
  intro ran
  exact ⟨_,_,(member_iff (argument_effect v a)).mpr ran,.done⟩

def executed (c : Context) (v : Option V) (b : Use) : Code V :=
  (member c .exec (argument v b)).bind fun
    | .normal result => .done result
    | _ => .blocked "expected a normal exec result"

theorem executed_iff {c v b t answer u} :
    Runs machine (executed c v b) t answer u ↔
      Invoked c .exec t (b.eval v) (.normal answer,u) := by
  rw [executed,Runs.bind_iff]
  constructor
  · rintro ⟨out,_,ran,last⟩
    cases out <;> cases last
    exact (member_iff (argument_effect v b)).mp ran
  intro ran
  exact ⟨_,_,(member_iff (argument_effect v b)).mpr ran,.done⟩

end JsProof.Test262.RegExpCompare.TwiceFlow

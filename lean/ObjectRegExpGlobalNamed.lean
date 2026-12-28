import ObjectRegExpContextExec
import ObjectRegExpNamedDispatch

/-! RegExpBuiltinExec with non-Unicode, possibly sticky global search
and named captures. The same layout controls capture bounds, the match
array and its optional groups object. Only the search reads the body.
The empty body in the publication record is never executed. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpGlobalNamed
open Values (Text Number)
open RegExpContext (Term Rule Modes)
open RegExpCore (AnswerId supported)
open RegExpUnit (Ops)
open Outcome (after Follows)

structure Program where
  body : Term
  names : RegExpNames.Names
  sticky : Bool
  modes : Modes
  deriving Lean.ToExpr, Repr

def Program.rule (p : Program) : Rule :=
  ⟨p.body,p.names.length,true,p.sticky,p.modes⟩

def Program.layout (p : Program) : RegExpNames.Program := ⟨.empty,p.names,true,false⟩

variable {S : Type} {p : Program} {s : Text} {ops : Ops S} {h t : Heap S}

def run (ops : Ops S) (p : Program) (h : Heap S) (i : ObjectId) (s : Text) :=
  if supported p.rule.header s then
    after (get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel) fun v t =>
      after (Strings.toNumber ops.strings t v) fun n u =>
        RegExpNames.publish ops p.layout s i (p.rule.search s n) u
  else none

def Executed (ops : Ops S) (p : Program) (h : Heap S) (i : ObjectId) (s : Text)
    (out : Outcome S AnswerId) :=
  supported p.rule.header s = true ∧
    Follows (Get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel) (fun v t =>
      Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber) (fun n u result =>
        ∃ hit, p.rule.Selected s n hit ∧ RegExpCore.last hit ≤ s.length ∧
          RegExpNames.Published ops p.layout s i hit u result)) out

theorem run_iff : run ops p h i s = some out ↔ Executed ops p h i s out := by
  rw [run,Executed]
  split
  next ok =>
    have small : p.layout.names.length < Arrays.maxLength :=
      (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2
    rw [and_iff_right ok]
    apply Outcome.after_iff (fun _ => get_iff.symm)
    intro v t
    apply Outcome.after_iff (fun _ => Strings.coerce_iff)
    intro n u
    rw [RegExpNames.publish_iff small]
    constructor
    · have selected : p.rule.Selected s n (p.rule.search s n) := RegExpContext.search_iff.mp rfl
      exact fun done => ⟨_,selected,RegExpContext.bounded selected,done⟩
    · rintro ⟨hit,selected,_,done⟩
      rw [RegExpContext.search_iff.mpr selected]
      exact done
  next no =>
    constructor
    · intro bad; cases bad
    · exact fun hit => False.elim (no hit.1)

theorem unique (a : Executed ops p h i s x) (b : Executed ops p h i s y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

variable {slots : RegExpDynamic.Slots Program}

theorem dynamic (lookup : RegExpExec.Read (RegExpDynamic.dispatch run ops slots fn)
    h i RegExpExec.execKey (.normal (.object fn),t)) (slot : slots i = some p) :
    RegExpExec.Executes (RegExpDynamic.dispatch run ops slots fn) h i s out ↔
      Executed ops p t i s out := by
  rw [← RegExpExec.run_iff,RegExpDynamic.dynamic run lookup slot,run_iff]

end JsProof.Objects.RegExpGlobalNamed

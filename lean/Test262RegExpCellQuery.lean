import Test262RegExpCellAssign
import Test262RegExpCellTarget

/-! A test observes non-nullness through the dynamic exec path.
The direct exec form observes null on a miss. lastIndex uses an
ordinary property read and SameValue on the resulting primitive. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCell
open Objects
open Values (Text)
open StringScripts (World)
open RegExpSetSite (Language Observed observed observe)
open RegExpCursor (Method)
open RegExpSteps (ops)

variable {α : Type} {m : Language α} {p : α}

def miss (m : Language α) (p : α) (i : ObjectId) (s : Text) (h : World) : Option World :=
  if (Method.exec.lookup i).check h then do
    let (.normal v,t) ← Strings.toText ops.strings h (.primitive (.text s)) | none
    let (.normal none,u) ← m.run p t i v | none
    return u
  else none

structure Missed (m : Language α) (p : α) (i : ObjectId) (s : Text) (h t : World) : Prop where
  lookup : (Method.exec.lookup i).Read h
  entered : ∃ a u, Strings.Coerced ops.strings h (.primitive (.text s)) .string
    ops.strings.codec.asText (.normal a,u) ∧ m.Executed p u i a (.normal none,t)

theorem missed (ok : miss m p i s h = some t) : Missed m p i s h t := by
  unfold miss at ok
  split at ok
  next found =>
    obtain ⟨⟨result,u⟩,convert,rest⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal a =>
      obtain ⟨⟨r,v⟩,called,done⟩ := Assign.bind_some_iff.mp rest
      cases r with
      | normal value =>
        cases value with
        | none =>
          cases done
          exact ⟨RegExpMatch.Lookup.read found,a,u,Strings.coerce_iff.mp convert,m.checked.mp called⟩
        | some => cases done
      | _ => cases done
    | _ => cases rest
  next => cases ok

def inspect (m : Language α) (p : α) (i : ObjectId) (h : World) : Query → Option World
  | .test s yes => observe m p i h (some (s,yes))
  | .miss s => miss m p i s h
  | .index n =>
    if RegExpExecArguments.read h i RegExpExec.lastKey (.number (.ofNat n)) then some h else none

inductive Inspected (m : Language α) (p : α) (i : ObjectId) (h : World) : Query → World → Prop
  | test : Observed m p i h (some (s,b)) t → Inspected m p i h (.test s b) t
  | miss : Missed m p i s h t → Inspected m p i h (.miss s) t
  | index : RegExpExecArguments.Saw h i RegExpExec.lastKey (.number (.ofNat n)) →
      Inspected m p i h (.index n) h

theorem inspected (ok : inspect m p i h q = some t) : Inspected m p i h q t := by
  cases q with
  | test => exact .test (observed ok)
  | miss => exact .miss (missed ok)
  | index =>
    rw [inspect] at ok
    split at ok
    next hit => cases ok;exact .index (RegExpExecArguments.saw hit)
    next => cases ok

end JsProof.Test262.RegExpCell

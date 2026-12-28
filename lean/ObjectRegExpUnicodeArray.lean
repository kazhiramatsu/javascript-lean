import ObjectRegExpArrayResult
import ObjectRegExpUnicode

/-! An array-valued result of a Unicode symbolic match can come from
the global collection or one intrinsic RegExp execution. Check the
identity of the dynamically read exec on the latter path. An unknown
callable could return an ordinary object instead. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpUnicode
open Values (Text)
open RegExpArrayResult (Driver Origin collected committed)
open RegExpMatches (request choose Chosen)
open RegExpExec (execKey)
open Outcome (after Follows)

variable {S : Type} {d : Driver S} {h t : Heap S} {i j : ObjectId} {s f : Text}

theorem captured (hit : Executed book native code h i s (.normal (some j),t)) :
    Origin native.arrayPrototype j t := by
  cases hit.2 with
  | normal _ converted =>
    cases converted with
    | normal _ chosen =>
      obtain ⟨_,_,_,done⟩ := chosen
      exact committed done

def library (d : Driver S) : RegExpMatches.Ops S :=
  {d.ops with exec := dispatch d.native d.slots d.exec}

def ordinary (d : Driver S) (i : ObjectId) (h : Heap S) :=
  match RegExpExec.get (library d).exec h i execKey,d.slots i with
  | some (.normal (.object fn),_),some _ => decide (fn = d.exec)
  | _,_ => false

theorem native_result (ok : ordinary d i h = true)
    (hit : RegExpExec.Executes (library d).exec h i s (.normal (some j),t)) :
    Origin d.native.arrayPrototype j t := by
  unfold ordinary at ok
  cases read : RegExpExec.get (library d).exec h i execKey with
  | none => rw [read] at ok;cases ok
  | some pair =>
    obtain ⟨value,u⟩ := pair
    rw [read] at ok
    cases value with
    | typeError | throwValue => cases ok
    | normal v =>
      cases v with
      | primitive | symbol => cases ok
      | object fn =>
        cases slot : d.slots i with
        | none => rw [slot] at ok;cases ok
        | some p =>
          rw [slot] at ok
          have eq : fn = d.exec := of_decide_eq_true ok
          subst fn
          have direct := dynamic (ops := d.native) (slots := d.slots) (fn := d.exec)
            (s := s) (RegExpExec.read_iff.mp read) slot
          exact captured (run_iff.mp (direct.symm.trans (RegExpExec.run_iff.mpr hit)))

def probe (d : Driver S) (i : ObjectId) (s f : Text) (h : Heap S) :=
  if (request i s f).global || ordinary d i h then choose (library d) i s f h else none

theorem probed (ok : probe d i s f h = some (.normal (.object j),t)) :
    Chosen (library d) i s f h (.normal (.object j),t) ∧ Origin d.native.arrayPrototype j t := by
  unfold probe at ok
  split at ok
  next enabled =>
    have hit := RegExpMatches.choose_iff.mp ok
    refine ⟨hit,?_⟩
    unfold Chosen at hit
    dsimp only at hit
    split at hit
    · cases hit with
      | normal _ done => exact collected done
    next no =>
      have ready : ordinary d i h = true := by
        cases global : (request i s f).global with
        | true => exact False.elim (no global)
        | false => rw [global] at enabled;exact enabled
      cases hit with
      | normal exec done =>
        rename_i val _
        cases val with
        | none => cases done
        | some => cases done;exact native_result ready exec
  next => cases ok

def array (d : Driver S) (h : Heap S) (i : ObjectId) (arg : Value) :=
  after (Strings.toText (library d).exec.strings h arg) fun s u =>
    after (RegExpFlags.access (library d).exec.getter d.flagsGetter
        (library d).exec.fuel u i Strings.Protocol.flags) fun flags v =>
      after (Strings.toText (library d).exec.strings v flags) (probe d i s)

theorem success (ok : array d h i arg = some (.normal (.object j),t)) :
    RegExpMatches.Executed (library d) h (.object i) arg (.normal (.object j),t) ∧
      Origin d.native.arrayPrototype j t := by
  have steps := (Outcome.after_iff (fun _ => Strings.coerce_iff) fun s _ =>
    Outcome.after_iff (fun _ => RegExpFlags.access_iff) fun _ _ =>
      Outcome.after_iff (next := fun f v out => probe d i s f v = some out)
        (fun _ => Strings.coerce_iff) fun _ _ => Iff.rfl).mp ok
  cases steps with
  | normal a rest =>
    cases rest with
    | normal b rest =>
      cases rest with
      | normal c done =>
        obtain ⟨chosen,made⟩ := probed done
        exact ⟨.normal a (.normal b (.normal c chosen)),made⟩

end JsProof.Objects.RegExpUnicode

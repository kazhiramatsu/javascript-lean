import FlowForOfProfile
import FlowKeyedMethods
import FlowKeyedWalkCursor
import Test262ForOfLiveScan

/-!
A dense array changes by push and pop. Map and Set requests use the
shared keyed method program and commit its actual updated table. A pull
uses the current length or skips tombstones at the saved physical slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfLiveComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf.Live (Atom Sample Collection Edit Changed Edited registered keyedKind)
variable {c d : Collection} {e : Edit} {es fs : List Edit}

open ForOf.Live (Scan Pull project)
variable {i : Nat} {out : Scan}

def change (e : Edit) : Code Collection Unit :=
  .read fun c => match c,e with
    | .array xs,.push x => if xs.length < 4294967295 then
        .write (.array (xs ++ [x])) (.done ()) else .blocked "array too long"
    | .array xs,.pop => .write (.array xs.dropLast) (.done ())
    | .keyed paired xs,.keys req =>
      (isolate xs (KeyedMethods.method registered (keyedKind paired) 1 req)).bind fun
        | (.normal _,next) => .write (.keyed paired next) (.done ())
        | _ => .blocked "collection method threw"
    | _,_ => .blocked "invalid receiver"

theorem change_eq (e : Edit) (c : Collection) :
    store (change e) c = ForOf.Live.change c e := by
  rw [change,store_read]
  cases c with
  | array xs =>
    cases e with
    | pop | keys => rfl
    | push =>
      rw [ForOf.Live.change]
      dsimp only
      by_cases room : xs.length < 4294967295
      · rw [ite_eq_left room,ite_eq_left room];rfl
      · rw [ite_eq_right room,ite_eq_right room];rfl
  | keyed paired xs =>
    cases e with
    | pop | push => rfl
    | keys req =>
      dsimp only
      rw [store_bind,isolate_eq,KeyedMethods.method_eq,ForOf.Live.change]
      cases Objects.Keyed.run registered (keyedKind paired) 1 xs req with
      | none => rfl
      | some r => cases r with | mk v ys => cases v <;> rfl

theorem change_iff : Trace (change e) c () d ↔ Changed c e d := by
  rw [Trace,store_trace,change_eq,ForOf.Live.changed_iff]

def edit := Flow.Series.compile change

theorem edit_eq (es : List Edit) (c : Collection) :
    store (edit es) c = ForOf.Live.edit c es := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    rw [edit,Flow.Series.compile,store_then,change_eq,ForOf.Live.edit]
    apply continue_eq
    intro d
    exact ih d

theorem edit_iff : Trace (edit es) c () d ↔ Edited c es d := by
  rw [Trace,store_trace,edit_eq,ForOf.Live.edited_iff]

theorem append : Trace (edit (es ++ fs)) c () d ↔
    ∃ m, Trace (edit es) c () m ∧ Trace (edit fs) m () d :=
  Flow.Series.trace_append

def pull (i : Nat) : Code Collection Scan :=
  .read fun c => match c with
    | .array xs => match xs.drop i with
      | [] => .done .done
      | x::_ => .done (.item (.one x) (i+1))
    | .keyed paired xs =>
      (KeyedWalk.advance xs (.openAt i)).bind fun reply => .done (project paired reply)

theorem pull_eq (i : Nat) (c : Collection) :
    effect (pull i) c = some (ForOf.Live.pull c i,c) := by
  rw [pull,effect]
  cases c with
  | array xs =>
    rw [ForOf.Live.pull]
    dsimp only
    cases xs.drop i <;> rfl
  | keyed paired xs =>
    dsimp only
    rw [sequence,KeyedWalk.advance_eq];rfl

theorem pull_iff : Trace (pull i) c out d ↔ Pull c i out ∧ c = d := by
  rw [Trace,trace_iff,pull_eq,Option.some.injEq,Prod.mk.injEq,ForOf.Live.pull_iff]

end JsProof.Test262.ForOfLiveComposition

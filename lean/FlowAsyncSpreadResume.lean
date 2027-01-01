import FlowAsyncSpreadCopy
import Test262AsyncSpreadSteps

/-!
An inner yield preserves the accumulated target and the remaining
literal. Only the final resumption performs a copy. A completed outer
yield has no successor in this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncSpreadComposition
open AsyncSpread
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

variable {W : Type}

def build (acc : Content) : List Part → Code W Pause
  | [] => .done ⟨.yielded,.reference 1 acc⟩
  | .put f :: rest => .read fun _ => match acc with
    | .record fields => build (.record (fields.put f)) rest
    | .array _ => .blocked "field requires object"
  | .spread depth :: rest => .done ⟨.suspended acc depth rest,undef⟩

def resumePlan (frame : Frame) (input : Item) : Code W Pause :=
  match frame with
  | .yielded => .blocked "outside generator fragment"
  | .suspended obj (n+1) rest => .done ⟨.suspended obj n rest,input⟩
  | .suspended obj 0 rest =>
      (isolate obj (copy input)).bind fun result => build result.2 rest

theorem build_eq (acc : Content) (xs : List Part) (w : W) :
    effect (build acc xs) w = (advance acc xs).map (fun p => (p,w)) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | spread => rfl
    | put f =>
      cases acc with
      | record fields => exact ih (.record (fields.put f))
      | array => rfl

theorem resume_eq (frame : Frame) (arg : Item) (w : W) :
    effect (resumePlan frame arg) w = (resume frame arg).map (fun p => (p,w)) := by
  cases frame with
  | yielded => rfl
  | suspended acc n rest =>
    cases n with
    | succ => rfl
    | zero =>
      rw [resumePlan,Flow.Linear.sequence,Flow.Linear.isolate_eq,copy_eq,resume]
      rcases spread acc arg with _|next
      · rfl
      · exact build_eq next rest w

def supply (arg : Item) : Code Pause Unit :=
  .read fun p => (resumePlan p.frame arg).bind fun q => .write q (.done ())

def supplyAll := Flow.Series.compile supply

theorem supply_eq (p : Pause) (args : List Item) :
    effect (supplyAll args) p = (resumeAll p args).map (Prod.mk ()) := by
  unfold supplyAll
  induction args generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [Flow.Series.compile,Flow.Linear.sequence,supply,effect,Flow.Linear.sequence,resume_eq,
      resumeAll]
    rcases resume p.frame x with _|q
    · rfl
    · exact ih q

theorem supply_append {p t : Pause} {xs ys : List Item} :
    Runs machine (supplyAll (xs ++ ys)) p () t ↔
      ∃ mid, Runs machine (supplyAll xs) p () mid ∧ Runs machine (supplyAll ys) mid () t :=
  Flow.Series.append

theorem nested (acc : Content) (rest : List Part) (xs : List Item) (previous last : Item) :
    effect (supplyAll (xs ++ [last])) ⟨.suspended acc xs.length rest,previous⟩ =
      (do advance (← spread acc last) rest).map (Prod.mk ()) := by
  rw [supply_eq,AsyncSpread.nested]

theorem yielded_array (xs : List Values.Datum) (id : Nat) (args : List Item) :
    Flow.VM.Trace expansion
      (Flow.VM.start (supplyAll (args ++ [literalArray id xs]))
        ⟨.suspended (.array []) args.length [],undef⟩)
      (Flow.VM.start (.done ()) ⟨.yielded,literalArray 1 xs⟩) := by
  rw [Flow.Linear.trace_iff,supply_eq,AsyncSpread.dense]
  rfl

end JsProof.Test262.AsyncSpreadComposition

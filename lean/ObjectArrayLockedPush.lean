import ObjectArrayLockedAccess
import ObjectArrayPushPrefix
import ObjectDelete

/-!
ECMA-262 2025 §§10.4.2.1 and 23.1.3.23. On an ordinary Array with
a pristine chain at the length index, preventing extensions makes a
non-empty push fail at its first write. That write cannot create the
index or advance length. Both exotic definition and the ordinary
Set projection reject the very same action.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Arrays.Locked
open Assign (indexKey lengthKey)
open Integrity (close)
variable {S : Type} {o : Object} {n : Nat}

def reject (out : Outcome S Bool) := (Deletion.enforce true out).map (fun _ => ())

def pushOps (call : Calls S) : ArrayEdit.Ops S where
  base := ArraySearch.ordinary call (fun _ _ => none) (fun h v => match v with
    | .primitive (.number x) => some (.normal (ArraySearch.truncate x),h)
    | _ => none)
  allocate := fun _ _ _ => none
  create := fun _ _ _ _ => none
  put h i k v := (Objects.set call h i k v (.object i) h.nodes.length).map reject
  erase := fun _ _ _ => none

def request (v : Value) (xs : List Value) : ArrayUpdate.Request :=
  ⟨.ends .push,.object 2,v::xs⟩

theorem Ready.measured (ready : Ready o n) (s : S) (call : Calls S) :
    let h := realm s (close o)
    ArrayEdit.measure (pushOps call) h 2 =
      some (.normal (ArraySearch.truncate (.ofNat n)),h) := by
  have hit : (pushOps call).base.get (realm s (close o)) 2 lengthKey =
      some (.normal (.primitive (.number (.ofNat n))),realm s (close o)) :=
    get_iff.mp (ready.get_length call s)
  exact ArrayEdit.measured hit

theorem Ready.push (ready : Ready o n) (idx : n < maxLength) (s : S)
    (call : Calls S) (v : Value) (xs : List Value)
    (fits : n+(v::xs).length ≤ ArraySearch.limit) :
    let h := realm s (close o)
    let plan := ArrayEnds.insert 2 n n (v::xs)
    ArrayUpdate.Executes (pushOps call) h (request v xs) (.typeError,h) plan.script.length ∧
      ArrayEdit.Steps (pushOps call) h plan.script ⟨.typeError,h,[.put 2 n v]⟩ ∧
      writeElement (close o) n true (indexKey n) v = (false,close o) ∧
      (close o).own (indexKey n) = none := by
  let h := realm s (close o)
  have first : (pushOps call).put h 2 (indexKey n) v = some (.typeError,h) := by
    change (Objects.set call h 2 (indexKey n) v (.object 2) h.nodes.length).map reject = _
    rw [set_iff.mp (ready.failed (Nat.le_refl n) idx call s v)]
    rfl
  have failed : ArrayEdit.Steps (pushOps call) h (ArrayEnds.insert 2 n n (v::xs)).script
      ⟨.typeError,h,[.put 2 n v]⟩ := by
    rw [ArrayEnds.push]
    exact .typeError first
  have small : n ≤ ArraySearch.limit := Nat.le_trans (Nat.le_add_right _ _) fits
  have init := ArrayUpdate.push_prepared (ready.measured s call) (ArraySearch.length_nat small) fits
  have no := ready.outside.refused (Nat.le_refl n) idx true {} v
  exact ⟨.ready init failed,failed,no.2.2.2,no.2.1⟩

theorem Ready.single_push (ready : Ready o n) (idx : n < maxLength) (s : S)
    (call : Calls S) (v : Value) :
    let h := realm s (close o)
    ArrayUpdate.Executes (pushOps call) h (request v []) (.typeError,h) 2 ∧
      Get call h 2 lengthKey (.object 2) h.nodes.length
        (.normal (.primitive (.number (.ofNat n))),h) ∧
      (close o).own (indexKey n) = none := by
  have fit : n+[v].length ≤ ArraySearch.limit := Nat.le_trans idx (by decide)
  obtain ⟨exec,_,_,absent⟩ := ready.push idx s call v [] fit
  rw [ArrayEnds.push] at exec
  exact ⟨exec,ready.get_length call s,absent⟩

end JsProof.Objects.Arrays.Locked

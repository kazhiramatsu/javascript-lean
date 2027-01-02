import JModelJSONWritePrepare
import ObjectJSONWriteLaws

/-!
Freeze the array length or object key sequence before traversing.
Each field sees the previous field's heap. The frame stack tracks the
current ancestor chain, so a repeated active container stops traversal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONWriteParts
open Objects
open JSONWrite (Ops Settings)
open Values (Text)
open JSONEffect (lift lifted followed chain)
open Flow.Linear (effect)
open AsyncMachine (Ends)
variable {S : Type} (ops : Ops S)

abbrev Writer (S : Type) := JSONWrite.Frame → ObjectId → Text → JSONEffect.Op S (Option Text)
def Models (writer : Writer S) (visit : JSONWrite.Write S) :=
  ∀ frame h i k, effect (writer frame i k) h = visit frame h i k

def keys (filter : JSONWrite.Filter) (i : ObjectId) (array : Bool) : JSONEffect.Op S (List Text) :=
  if array then
    JSONEffect.proceed (lift fun h => ops.length h i) fun n =>
      .done (.normal ((List.range n).map Reviver.index))
  else
    match filter with
    | .list ks => .done (.normal ks)
    | _ => lift fun h => ops.keys h i

def members (writer : Writer S) (inner : JSONWrite.Frame) (i : ObjectId) (array : Bool) :
    List Text → JSONEffect.Op S (List Text)
  | [] => .done (.normal [])
  | key::more =>
    JSONEffect.proceed (writer inner i key) fun value =>
      JSONEffect.proceed (members writer inner i array more) fun tail =>
        .done (.normal (JSONWrite.part array inner.settings.gap key value ++ tail))

def gather (writer : Writer S) (frame : JSONWrite.Frame) (i : ObjectId) (array : Bool)
    (ks : List Text) : JSONEffect.Op S (Option Text) :=
  JSONEffect.proceed (members writer (frame.inside i) i array ks) fun items =>
    lift fun h => JSONWrite.token h (JSONWrite.format array frame items)

def container (writer : Writer S) (frame : JSONWrite.Frame) (i : ObjectId) (array : Bool) :
    JSONEffect.Op S (Option Text) :=
  if JSONWrite.repeats i frame.stack then .done .typeError
  else JSONEffect.proceed (keys ops frame.settings.filter i array) (gather writer frame i array)

variable {writer : Writer S} {visit : JSONWrite.Write S}
  (frame : JSONWrite.Frame) (i : ObjectId) (array : Bool) (ks : List Text) (h : Heap S)

theorem snapshot (f : JSONWrite.Filter) : effect (keys ops f i array) h = JSONWrite.fields ops f i array h := by
  unfold keys JSONWrite.fields
  cases array with
  | true =>
    change effect (JSONEffect.proceed _ _) _ = _
    rw [followed,lifted]
    exact chain rfl fun _ _ => rfl
  | false =>
    cases f with
    | list => rfl
    | _ => exact lifted _ _

theorem visited (ok : Models writer visit) :
    effect (members writer frame i array ks) h = JSONWrite.members visit frame i array ks h := by
  induction ks generalizing h with
  | nil => rfl
  | cons k ks ih =>
    rw [members,followed,ok,JSONWrite.members]
    refine chain rfl fun x t => ?_
    rw [followed,ih]
    exact chain rfl fun _ _ => rfl

theorem gathered (ok : Models writer visit) :
    effect (gather writer frame i array ks) h = JSONWrite.gather visit frame i array ks h := by
  rw [gather,followed,visited _ _ _ _ _ ok,JSONWrite.gather]
  exact chain rfl fun _ _ => lifted _ _

theorem container_eq (ok : Models writer visit) :
    effect (container ops writer frame i array) h =
      JSONWrite.container ops visit frame i array h := by
  rw [container,JSONWrite.container]
  cases JSONWrite.repeats i frame.stack
  · change effect (JSONEffect.proceed _ _) _ = _
    rw [followed,snapshot]
    exact chain rfl fun _ _ => gathered _ _ _ _ _ ok
  · rfl

theorem cycle (busy : i ∈ frame.stack) :
    Ends (container ops writer frame i array) h .typeError h := by
  rw [container,(JSONWrite.repeats_iff _ _).mpr busy]
  exact AsyncMachine.relation.mpr .done

theorem first_error {k err t} (thrown : Ends (writer frame i k) h (.throwValue err) t) :
    Ends (members writer frame i array (k::ks)) h (.throwValue err) t := by
  rw [members]
  exact JSONEffect.raises thrown

end JsProof.JSCert.Registered.JSONWriteParts

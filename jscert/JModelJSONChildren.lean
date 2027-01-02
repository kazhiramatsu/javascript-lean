import JModelJSONEffect
import ObjectJSONReviverEdition

/-!
Enumerate the array indices or take the ordinary key snapshot once,
then visit each such name with the current heap. A refused deletion or
write still continues. An abrupt update suppresses all siblings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONChildren
open Values (Text)
open Objects
open Reviver (Edition Ops)
open JSONEffect
open Flow.Linear (effect)
open AsyncMachine (Ends)
variable {S : Type}

abbrev Visit (S : Type) := Edition → ObjectId → Text → JSONEffect.Op S Objects.Value

def Models (visit : Visit S) (act : Reviver.Invocation S) :=
  ∀ ed i k h, effect (visit ed i k) h = act ed h i k

def keys (ops : Ops S) (i : ObjectId) : JSONEffect.Op S (List Text) :=
  JSONEffect.proceed (lift fun h => ops.isArray h i) fun array =>
    if array then
      JSONEffect.proceed (lift fun h => ops.length h i) fun n =>
        .done (.normal ((List.range n).map Reviver.index))
    else lift fun h => ops.keys h i

def rewrite (ops : Ops S) (i : ObjectId) (key : Text) (v : Objects.Value) : JSONEffect.Op S Bool :=
  if v = .undef then lift fun h => ops.remove h i key
  else lift fun h => ops.createData h i key v

def each (ops : Ops S) (visit : Visit S) (info : Text → Edition) (i : ObjectId) :
    List Text → JSONEffect.Op S Unit
  | [] => .done (.normal ())
  | name::ks =>
    JSONEffect.proceed (visit (info name) i name) fun v =>
      JSONEffect.proceed (rewrite ops i name v) fun _ => each ops visit info i ks

variable (ops : Ops S) (i : ObjectId) (s : Heap S)

theorem names : effect (keys ops i) s = Reviver.names ops s i := by
  rw [keys,followed,lifted,Reviver.names]
  refine chain rfl ?_
  intro array t
  cases array
  · exact lifted _ _
  · change effect (JSONEffect.proceed _ _) _ = _
    rw [followed,lifted]
    exact chain rfl fun _ _ => rfl

theorem rewritten (k : Text) (v : Objects.Value) :
    effect (rewrite ops i k v) s = Reviver.update ops i k v s := by
  rw [rewrite,Reviver.update]
  by_cases h : v = .undef
  · rw [ite_eq_left h,ite_eq_left h,lifted]
  · rw [ite_eq_right h,ite_eq_right h,lifted]

variable {visit : Visit S} {act : Reviver.Invocation S} {info : Text → Edition}

theorem walked (ok : Models visit act) (xs : List Text) :
    effect (each ops visit info i xs) s = Reviver.children ops act info i xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons k ks ih =>
    rw [each,followed,ok,Reviver.children]
    refine chain rfl fun v t => ?_
    rw [followed,rewritten]
    exact chain rfl fun _ u => ih u

theorem continuing {name ks v t accepted u out w}
    (first : Ends (visit (info name) i name) s (.normal v) t)
    (second : Ends (rewrite ops i name v) t (.normal accepted) u) :
    Ends (each ops visit info i (name::ks)) s out w ↔ Ends (each ops visit info i ks) u out w := by
  rw [each,JSONEffect.normal first,JSONEffect.normal second]

theorem stopping {name ks v t err u}
    (first : Ends (visit (info name) i name) s (.normal v) t)
    (second : Ends (rewrite ops i name v) t (.throwValue err) u) :
    Ends (each ops visit info i (name::ks)) s (.throwValue err) u := by
  rw [each,JSONEffect.normal first]
  exact raises second

end JsProof.JSCert.Registered.JSONChildren

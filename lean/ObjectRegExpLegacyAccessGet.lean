import ObjectRegExpLegacyAccessCall

/-! Access via ordinary descriptors, including an inherited property
or a Reflect receiver unrelated to the base used by the search. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpLegacyAccess
open Values (Text)

variable {S : Type} {h : World S} {home base fuel : Nat} {n : Name}
  {r v : Value} {cast : Convert S} {b : Bool}

def Exposes (h : World S) (home base : ObjectId) (n : Name) (fuel : Nat) :=
  search h base n.key fuel = some (some ⟨home,n.descriptor⟩)

theorem from_home (node : h.node home = some (constructor p)) (n : Name) :
    Exposes h home home n 1 := by
  rw [Exposes,search,node]
  dsimp only
  rw [owns]

theorem inherited {o : Object} (child : h.node base = some o)
    (link : o.prototype = some mid) (miss : o.own n.key = none)
    (rest : Exposes h home mid n fuel) : Exposes h home base n (fuel+1) := by
  rw [Exposes,search,child]
  dsimp only
  rw [miss]
  dsimp only
  rw [link]
  exact rest

theorem ordinary_get (found : Exposes h home base n fuel) :
    Get (call home cast) h base n.key r fuel (read home n r h) := by
  rw [get_iff,get,found]
  change some (call home cast n.getter r [] h) = _
  rw [getter_call]

theorem ordinary_set (found : Exposes h home base n fuel) (w : n.setter = some (setterId b)) :
    Set (call home cast) h base n.key v r fuel
      (Outcome.map (fun _ => true) (write home cast r [v] h)) := by
  rw [set_iff,set,found]
  change writeDescriptor (call home cast) h n.key v r
    (some (.accessor (some n.getter) n.setter false true)) = _
  rw [w,writeDescriptor,setter_call]

theorem missing_setter (found : Exposes h home base n fuel) (no : n.setter = none) :
    Set (call home cast) h base n.key v r fuel (.normal false,h) := by
  rw [set_iff,set,found]
  change writeDescriptor (call home cast) h n.key v r
    (some (.accessor (some n.getter) n.setter false true)) = _
  rw [no,writeDescriptor]

theorem refused_get (found : Exposes h home base n fuel) (ne : r ≠ .object home) :
    Get (call home cast) h base n.key r fuel (.typeError,h) := by
  have ok := ordinary_get (cast := cast) (r := r) found
  rw [read,ite_eq_right ne] at ok
  exact ok

theorem refused_set (found : Exposes h home base n fuel) (w : n.setter = some (setterId b))
    (ne : r ≠ .object home) :
    Set (call home cast) h base n.key v r fuel (.typeError,h) := by
  have ok := ordinary_set (cast := cast) (r := r) (v := v) found w
  rw [write,ite_eq_right ne] at ok
  exact ok

end JsProof.Objects.RegExpLegacyAccess

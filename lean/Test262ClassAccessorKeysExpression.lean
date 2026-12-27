import Test262ClassAccessorKeysResume

/-!
String addition returns concatenated UTF-16 units. Its assignment leaves
the new value visible to the next computation. A lookup on the allocated
null-prototype object uses the ordinary [[HasProperty]] search.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassAccessorKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open ClassStatic (StateAfter)
open JsProof.Test262.Runtime (Lexeme)

def Join.value (x : Join) := literal (x.left ++ x.right)
def Join.save (x : Join) (s : Stage) := s.change (put s.heap "_" x.value)

def joined (first second : Join) (g b : Bool) (h : World) : Option Stage := do
  let s ← start "C" h
  let u ← install (first.save s) g .getter first.value
  let t ← install (second.save u) b .setter second.value
  return t.publish

def Joined (first second : Join) (g b : Bool) (h : World) (z : Stage) :=
  ∃ s u t, Started "C" h s ∧
    Installed (first.save s) g .getter first.value u ∧
    Installed (second.save u) b .setter second.value t ∧ z = t.publish

theorem Join.computed (x : Join) (s : Stage) :
    Compound.compute .add (literal x.left) (literal x.right) = some (.normal x.value) ∧
    ObjectBox.lookup (x.save s).heap "_" = some x.value := ⟨rfl,rfl⟩

variable {g b : Bool} {first second : Join} {s u t : Stage}
  {h : World} {k : Text} {kind : ClassStatic.Kind}

theorem joined_iff : joined first second g b h = some t ↔ Joined first second g b h t := by
  constructor
  · intro ok
    obtain ⟨_,built,ok⟩ := unpack ok
    obtain ⟨_,get,ok⟩ := unpack ok
    obtain ⟨_,set,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,started_iff.mp built,install_iff.mp get,install_iff.mp set,rfl⟩
  · rintro ⟨_,_,_,built,get,set,rfl⟩
    exact repack (started_iff.mpr built)
      (repack (install_iff.mpr get) (repack (install_iff.mpr set) rfl))

theorem text_key (h : World) (x : Text) :
    plain.toKey h (literal x) = some (.normal (.string x),h) := rfl

theorem Installed.preserves (ok : Installed s g kind (literal k) t) :
    t.heap.extra = s.heap.extra := by
  obtain ⟨_,_,convert,same⟩ := ok.locals
  rw [text_key] at convert
  cases convert
  exact same

theorem Joined.last (ok : Joined first second g b h t) :
    ObjectBox.lookup t.heap "_" = some second.value := by
  obtain ⟨_,_,_,_,_,last,rfl⟩ := ok
  change ObjectBox.lookup (put _ "C" _) "_" = _
  unfold ObjectBox.lookup put
  rw [last.preserves]
  rfl

def empty (h : World) : World :=
  let (id,t) := h.allocate {prototype := none}
  put t "empty" (.object id)

def member (h : World) (label : Text) : Option V := do
  let .object id ← ObjectBox.lookup h "empty" | none
  let hit ← search h id (.string label) h.nodes.length
  return flag hit.isSome

def Membership (h : World) (label : Text) (v : V) :=
  ∃ id hit, ObjectBox.lookup h "empty" = some (.object id) ∧
    Search h id (.string label) h.nodes.length hit ∧ v = flag hit.isSome

theorem member_iff {v : V} : member h k = some v ↔ Membership h k v := by
  constructor
  · intro ok
    obtain ⟨value,found,ok⟩ := unpack ok
    cases value with
    | object id =>
      obtain ⟨_,seen,done⟩ := unpack ok
      cases done
      exact ⟨_,_,found,search_iff.mpr seen,rfl⟩
    | _ => cases ok
  · rintro ⟨_,_,found,seen,rfl⟩
    exact repack found (repack (search_iff.mp seen) rfl)

theorem missing (h : World) (k : Text) :
    Membership (empty h) k (flag false) := by
  refine ⟨h.nodes.length,none,rfl,?_,rfl⟩
  have size : (empty h).nodes.length = h.nodes.length + 1 := by
    change (h.nodes ++ [_]).length = _
    rw [List.length_append]
    rfl
  rw [size]
  exact .missing (o := {prototype := none}) (h.node_allocate _) rfl rfl
end JsProof.Test262.ClassAccessorKeys

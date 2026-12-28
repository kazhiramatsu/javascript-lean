import Test262RegExpGroupViewKeys

/-! Follow the actual groups or indices.groups property chain for
every assertion. An absent capture may be observed as undefined.
Expected strings, index pairs and key arrays are distinct operands. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGroupView
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpIndexView (absentName)
open RegExpExecArguments (Saw read saw)
open RegExpMatch (Lookup)

inductive Query where
  | value (name expected : Text)
  | absent (name : Text)
  | pair (name : Text) (first limit : Nat)
  | keys (names : List Text)
  deriving Lean.ToExpr

def observe (h : World) (i : ObjectId) (d : Bool) : Query → Option World
  | .keys names => checkKeys h i d names
  | .value name expected => do
    let g ← ref h i d
    if read h g (.string name) (.text expected) then return h
    none
  | .absent name => do
    let g ← ref h i d
    if read h g (.string name) .undef && absentName.check h then return h
    none
  | .pair name first limit => do
    let g ← ref h i d
    let j ← child h g (.string name)
    checkArray h j (range first limit)

inductive Observed (h : World) (i : ObjectId) (d : Bool) : Query → World → Prop where
  | keys : CheckedKeys h i d names t → Observed h i d (.keys names) t
  | field : Reference h i d g → Saw h g (.string name) (.text expected) →
      Observed h i d (.value name expected) h
  | missing : Reference h i d g → Saw h g (.string name) .undef → absentName.Read h →
      Observed h i d (.absent name) h
  | pair : Reference h i d g → Child h g (.string name) j →
      ComparedTo h j (range first limit) t → Observed h i d (.pair name first limit) t

theorem observed (ok : observe h i d q = some t) : Observed h i d q t := by
  cases q with
  | keys => exact .keys (checkedKeys ok)
  | value =>
    rw [observe] at ok
    obtain ⟨_,seen,done⟩ := Assign.bind_some_iff.mp ok
    split at done
    next yes => cases done;exact .field (reference seen) (saw yes)
    next => cases done
  | absent =>
    rw [observe] at ok
    obtain ⟨_,seen,done⟩ := Assign.bind_some_iff.mp ok
    split at done
    next yes =>
      cases done
      obtain ⟨prop,global⟩ := Bool.and_eq_true_iff.mp yes
      exact .missing (reference seen) (saw prop) (Lookup.read global)
    next => cases done
  | pair =>
    rw [observe] at ok
    obtain ⟨_,seen,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,item,done⟩ := Assign.bind_some_iff.mp more
    exact .pair (reference seen) (accessed item) (compared done)

def observations (i : ObjectId) (d : Bool) : List Query → World → Option World
  | [],h => some h
  | q :: rest,h => do observations i d rest (← observe h i d q)

inductive AllSeen (i : ObjectId) (d : Bool) : List Query → World → World → Prop where
  | nil : AllSeen i d [] h h
  | cons : Observed h i d q u → AllSeen i d rest u t → AllSeen i d (q :: rest) h t

theorem all_seen (ok : observations i d qs h = some t) : AllSeen i d qs h t := by
  induction qs generalizing h with
  | nil => cases ok;exact .nil
  | cons q qs ih =>
    rw [observations] at ok
    obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (observed first) (ih rest)

end JsProof.Test262.RegExpGroupView

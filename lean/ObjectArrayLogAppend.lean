import ObjectArrayDescriptor
import ObjectArrayEdit
import ObjectRegExpMatchAppend

/-! The two strict writes of push on a plain growing string array.
Require absence on the full searched chain before creating a slot.
The subsequent length write must validate against the new length. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ArrayLog
open Values (Text)
variable {S : Type} {h t : Heap S} {i : ObjectId}

def put (h : Heap S) (i : ObjectId) (k : Key) (v : Value) : Option (Outcome S Unit) := do
  let o ← h.node i
  let (n,true) ← Arrays.lengthOf o | none
  match v with
  | .primitive (.number x) =>
    if k = Assign.lengthKey ∧ Arrays.fromNumber o n true {} x = some (true,o)
    then return (.normal (),h)
    else none
  | .primitive (.text s) => do
    guard (k = Assign.indexKey n)
    let .none ← search h i k 3 | none
    return (.normal (),← RegExpMatches.append h i n s)
  | _ => none

theorem appended (ok : put h i k (.primitive (.text s)) = some out) :
    ∃ n t, k = Assign.indexKey n ∧ Search h i k 3 none ∧
      RegExpMatches.Appended h i n s t ∧ out = (.normal (),t) := by
  obtain ⟨_,_,a⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨n,w⟩,_,b⟩ := Assign.bind_some_iff.mp a
  cases w with
  | false => cases b
  | true =>
    obtain ⟨_,same,c⟩ := Assign.bind_some_iff.mp b
    obtain ⟨hit,read,d⟩ := Assign.bind_some_iff.mp c
    cases hit with
    | some => cases d
    | none =>
      obtain ⟨u,wrote,done⟩ := Assign.bind_some_iff.mp d
      cases done
      exact ⟨n,u,(by unfold guard at same;split at same <;> first | assumption | cases same),search_iff.mpr read,RegExpMatches.append_iff.mp wrote,rfl⟩

theorem resized (ok : put h i k (.primitive (.number x)) = some out) :
    ∃ o n, h.node i = some o ∧ Arrays.lengthOf o = some (n,true) ∧
      k = Assign.lengthKey ∧ Arrays.fromNumber o n true {} x = some (true,o) ∧ out = (.normal (),h) := by
  obtain ⟨o,node,a⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨n,w⟩,len,b⟩ := Assign.bind_some_iff.mp a
  cases w with
  | false => cases b
  | true =>
    dsimp only at b
    split at b
    next good => cases b;exact ⟨o,n,node,len,good.1,good.2,rfl⟩
    next => cases b

def ops (base : ArraySearch.Ops S) : ArrayEdit.Ops S :=
  ⟨base,fun _ _ _ => none,fun _ _ _ _ => none,put,fun _ _ _ => none⟩

def request (i : ObjectId) (s : Text) : ArrayUpdate.Request :=
  ⟨.ends .push,.object i,[.primitive (.text s)]⟩

def push (base : ArraySearch.Ops S) (h : Heap S) (i : ObjectId) (s : Text) : Option (Heap S) := do
  let (.normal _,u) ← ArrayUpdate.invoke (ops base) h (request i s) 2 | none
  return u

def Pushed (base : ArraySearch.Ops S) (h : Heap S) (i : ObjectId) (s : Text) (t : Heap S) :=
  ∃ v n, ArrayUpdate.Executes (ops base) h (request i s) (.normal v,t) n ∧ n ≤ 2

theorem pushed (ok : push base h i s = some t) : Pushed base h i s t := by
  obtain ⟨_,hit,tail⟩ := Assign.bind_some_iff.mp ok
  split at tail
  next => cases tail;exact ⟨_,ArrayUpdate.invoke_iff.mp hit⟩
  next => cases tail

end JsProof.Objects.ArrayLog

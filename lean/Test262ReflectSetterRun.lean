import Test262ReflectSetterCall

/-! Validate the reached descriptor before entering the setter. This
specialized normal path has a derivation using Reflect.set, including
the implicit receiver when the third argument is the last supplied. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectSetter
open Objects
open DescriptorScripts (Store V)

structure Ready where
  heap : Store
  method : ObjectId
  owner : ObjectId
  target : ObjectId
  receiver : Option ObjectId

def prepare (p : Code) : Option Ready := do
  let h ← setup DescriptorScripts.fresh p.initial
  let owner ← objectId h p.owner
  let (fn,t) ← install h owner p.field
  let u ← setup t p.later
  let s ← declare u p.result .undef
  let target ← objectId s p.target
  let r ← match p.receiver with
    | none => some none
    | some x => (objectId s x).map some
  return ⟨s,fn,owner,target,r⟩

def read (h : Store) : Operand → Option V
  | .read x => DescriptorScripts.lookup h x
  | .literal d => some (.primitive d)
  | .argument x index => do
    let .object i ← DescriptorScripts.lookup h x | none
    guard (h.extra.argumentObjects.contains i)
    let k := index.elim Assign.lengthKey Assign.indexKey
    let some (.data v _ _ _) := (← h.node i).own k | none
    return v

def compare (h : Store) : List (Operand × Operand) → Bool
  | [] => true
  | (x,y)::xs =>
    match read h x,read h y with
    | some a,some b => Test262.Properties.same a b && compare h xs
    | _,_ => false

inductive Observed (h : Store) : List (Operand × Operand) → Prop where
  | empty : Observed h []
  | more : read h x = some a → read h y = some b → Test262.Properties.same a b = true →
      Observed h xs → Observed h ((x,y)::xs)

theorem observed {h : Store} {xs : List (Operand × Operand)} (ok : compare h xs = true) :
    Observed h xs := by
  induction xs with
  | nil => exact .empty
  | cons pair xs ih =>
    obtain ⟨x,y⟩ := pair
    rw [compare] at ok
    cases fst : read h x <;> cases snd : read h y <;> rw [fst,snd] at ok <;> try cases ok
    rw [Bool.and_eq_true] at ok
    obtain ⟨same,rest⟩ := ok
    exact .more fst snd same (ih rest)

def expected (r : Ready) : Found := ⟨r.owner,.accessor none (some r.method) false false⟩

def run (strict : Bool) (p : Code) : Option Store := do
  let r ← prepare p
  let hit ← search r.heap r.target (.string p.key) r.heap.nodes.length
  guard (decide (hit = some (expected r)))
  let (_,t) ← enter strict p.setter (.object (r.receiver.getD r.target)) [.primitive p.value] r.heap
  let u := DescriptorScripts.bindName t p.result (.primitive (.flag true))
  guard (compare u p.checks)
  return u

def Executed (strict : Bool) (p : Code) (u : Store) : Prop :=
  ∃ r reply t, prepare p = some r ∧
    Search r.heap r.target (.string p.key) r.heap.nodes.length (some (expected r)) ∧
    enter strict p.setter (.object (r.receiver.getD r.target)) [.primitive p.value] r.heap =
      some (reply,t) ∧
    Reflection.Executes (ops strict r.method p.setter) r.heap .write (.object r.target)
      (arguments p.key (.primitive p.value) r.receiver) (.normal (.primitive (.flag true)),t) ∧
    u = DescriptorScripts.bindName t p.result (.primitive (.flag true)) ∧ Observed u p.checks

theorem executed {strict : Bool} {p : Code} {u : Store} (ok : run strict p = some u) :
    Executed strict p u := by
  obtain ⟨r,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨hit,searched,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨eq,next⟩ := DescriptorScripts.guard_then.mp rest
  have found := search_iff.mpr searched
  have same : hit = some (expected r) := of_decide_eq_true eq
  subst hit
  obtain ⟨⟨reply,t⟩,called,last⟩ := Assign.bind_some_iff.mp next
  obtain ⟨checks,eq⟩ := DescriptorScripts.guard_then.mp last
  cases eq
  exact ⟨r,reply,t,init,found,called,reflected found called,rfl,observed checks⟩

end JsProof.Test262.ReflectSetter

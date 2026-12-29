import ObjectArgumentList

/-! CreateListFromArrayLike with the property-key type restriction
of Proxy [[OwnPropertyKeys]]. Check the type immediately after each
indexed Get. A wrong element produces TypeError before any later Get.
The independent argument-list derivations also cover abrupt length
conversion and retain the post-state of a failing getter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Proxies.KeyList
open FunctionDispatch.Effects (provide Collected Failed collected_iff failed_iff failure)
open ArraySearch (Ops Offset)
variable {S : Type}

def key : Value → Option Key
  | .primitive (.text name) => some (.string name)
  | .symbol id => some (.symbol id)
  | _ => none

def checked (ops : Ops S) : Ops S :=
  {ops with get := fun h i k => do
    let out ← ops.get h i k
    if k = Assign.lengthKey then return out
    out.bind fun v t =>
      if (key v).isSome then some (.normal v,t)
      else some (.typeError,t)}

def numeric (call : Calls S) : Ops S :=
  ArraySearch.ordinary call (fun _ _ => none) fun h v => match v with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none

def read (ops : Ops S) (limit : Nat) (h : Heap S) (i : ObjectId) :
    Option (Outcome S (List Key)) := do
  let out ← provide (checked ops) limit h i
  out.bind fun xs t => do
    let keys ← xs.mapM key
    return (.normal keys,t)

variable {ops : Ops S} {i limit : Nat} {h t : Heap S} {keys : List Key}

theorem length_get (ops : Ops S) (h : Heap S) (i : ObjectId) :
    (checked ops).get h i Assign.lengthKey = ops.get h i Assign.lengthKey := by
  dsimp only [checked]
  cases ops.get h i Assign.lengthKey <;> rfl

theorem invalid {k : Key} {v : Value} (index : k ≠ Assign.lengthKey)
    (seen : ops.get h i k = some (.normal v,t)) (bad : key v = none) :
    (checked ops).get h i k = some (.typeError,t) := by
  dsimp only [checked]
  rw [seen]
  change (if k = Assign.lengthKey then some (Objects.Completion.normal v,t)
    else if (key v).isSome then some (.normal v,t) else some (.typeError,t)) = _
  rw [ite_eq_right index]
  rw [bad]
  rfl

def Obtained (ops : Ops S) (limit : Nat) (h : Heap S) (i : ObjectId)
    (keys : List Key) (t : Heap S) : Prop :=
  ∃ xs, Collected (checked ops) h i limit xs t ∧ xs.mapM key = some keys

theorem read_iff : read ops limit h i = some (.normal keys,t) ↔ Obtained ops limit h i keys t := by
  unfold read
  constructor
  · intro ok
    obtain ⟨⟨result,s⟩,got,next⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal xs =>
      obtain ⟨ks,parsed,last⟩ := Assign.bind_some_iff.mp next
      cases last
      exact ⟨xs,collected_iff.mp got,parsed⟩
    | _ => cases next
  · rintro ⟨xs,steps,parsed⟩
    exact Assign.bind_some_iff.mpr ⟨_,collected_iff.mpr steps,
      Assign.bind_some_iff.mpr ⟨_,parsed,rfl⟩⟩

theorem aborted_iff {error : Option Value} :
    read ops limit h i = some (failure error,t) ↔ Failed (checked ops) h i limit error t := by
  rw [← failed_iff]
  unfold read
  constructor
  · intro ok
    obtain ⟨⟨result,s⟩,got,next⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal xs =>
      obtain ⟨_,_,last⟩ := Assign.bind_some_iff.mp next
      cases error <;> cases last
    | _ => cases error <;> cases next; exact got
  · intro ok
    rw [ok]
    cases error <;> rfl

end JsProof.Objects.Proxies.KeyList

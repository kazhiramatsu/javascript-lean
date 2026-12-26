import ObjectAssignFrame

/-! ToObject for the isolated, non-integer-indexed source profile.
String wrappers materialize the read-only code-unit properties in
ECMA-262 (2025) §10.4.3. The caller supplies the prototype and the
private storage for the wrapped primitive. We require strings to be
short enough that every materialized index is an array index. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Assign
open Values

def indexKey (index : Nat) : Key := .string ((Nat.toDigits 10 index).map Char.toNat)
def lengthKey : Key := .string [108,101,110,103,116,104]

def stringEntries : Nat → Text → List (Key × Descriptor)
  | _, [] => []
  | n, u :: rest =>
      (indexKey n,.data (.primitive (.text [u])) false true false) :: stringEntries (n+1) rest

def wrapper (proto : Value → Option ObjectId) (input : Value) : Option Object :=
  match input with
  | .primitive .null | .primitive .undef | .object _ => none
  | .primitive (.text units) =>
    if units.length ≤ 4294967295 ∧ units.all (fun u => u < 65536) then
      let length := Descriptor.data (.primitive (.number (Number.ofNat units.length))) false false false
      some {prototype := proto input, properties := stringEntries 0 units ++ [(lengthKey,length)]}
    else none
  | _ => some {prototype := proto input}

variable {S : Type}

def freshBox (proto : Value → Option ObjectId) (remember : S → ObjectId → Value → S) :
    Boxing S := fun h v => do
  let o ← wrapper proto v
  let (id,withObject) := h.allocate o
  return (.normal id,{withObject with extra := remember h.extra id v})

theorem stringEntries_length (n : Nat) (s : Text) : (stringEntries n s).length = s.length := by
  induction s generalizing n with
  | nil => rfl
  | cons u s ih => rw [stringEntries,List.length_cons,List.length_cons,ih]

theorem stringEntries_unit (n : Nat) (s : Text) {u : Nat} {tail : Text} :
    (stringEntries n (s ++ u :: tail)).drop s.length =
      (indexKey (n+s.length),.data (.primitive (.text [u])) false true false) ::
        stringEntries (n+s.length+1) tail := by
  induction s generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,stringEntries,List.length_cons,List.drop_succ_cons,ih,
      Nat.succ_add]
    rfl

theorem freshBox_effect {proto : Value → Option ObjectId} {remember : S → ObjectId → Value → S}
    {v : Value} {h : Heap S} {out : Outcome S ObjectId}
    (hit : freshBox proto remember h v = some out) :
    ∃ id o, wrapper proto v = some o ∧ out.1 = .normal id ∧
      h.node id = none ∧ out.2.node id = some o ∧
      out.2.extra = remember h.extra id v ∧
      ∀ i old, h.node i = some old → out.2.node i = some old := by
  unfold freshBox at hit
  cases found : wrapper proto v with
  | none => rw [found] at hit; cases hit
  | some o =>
    rw [found] at hit
    cases hit
    exact ⟨_,o,rfl,rfl,h.allocate_fresh o,h.node_allocate o,rfl,
      fun _ _ existsAt => Heap.allocate_preserves existsAt o⟩

theorem freshBox_preserves (proto : Value → Option ObjectId) (remember : S → ObjectId → Value → S)
    (j : ObjectId) (o : Object) : BoxPreserves (freshBox proto remember) j o := by
  intro h v out hit ran
  obtain ⟨_,_,_,_,_,_,_,kept⟩ := freshBox_effect ran
  exact kept _ _ hit

end JsProof.Objects.Assign

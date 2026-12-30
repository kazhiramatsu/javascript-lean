import ObjectLiteralCallbackTemplate

/-! The callback is strict. Its first assertion checks the untouched
thisArgument before reading searchString, position and string.
Unsupported calls and failing assertions have no success path. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralCallback
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)

def job (id : ObjectId) (s q : Text) : Functional.Job := ⟨.object id,s,q⟩

def runBody (b : Body) : List Value → Option Text
  | [.primitive (.text q),.primitive (.number pos),.primitive (.text s)] =>
    let i := ArraySearch.toLength (ArraySearch.truncate pos)
    if pos = .ofNat i ∧ i+q.length ≤ s.length ∧ s.length ≤ ArraySearch.limit then
      some (b.eval s q i)
    else none
  | _ => none

variable {S : Type}

def invoke (id : ObjectId) (b : Body) (h : Heap S) (f this : Value)
    (args : List Value) : Option (Outcome S Value) := do
  if f ≠ .object id ∨ this ≠ .undef then none else
    return (.normal (.primitive (.text (← runBody b args))),h)

def methods (id : ObjectId) (b : Body) : Ops S where
  codec := ⟨fun _ => none,fun _ => none,fun _ => none⟩
  toPrimitive := 0
  isRegExp := fun _ _ => none
  conversion := ⟨fun _ _ _ => none,fun _ f => decide (f = .object id),invoke id b⟩

variable {id : ObjectId} {b : Body} {h : Heap S} {s q : Text} {i : Nat}

theorem strict_receiver {f this : Value} {args : List Value} {out : Outcome S Value}
    (ok : invoke id b h f this args = some out) : this = .undef ∧ f = .object id := by
  unfold invoke at ok
  split at ok
  next => cases ok
  next good =>
    constructor
    · exact Decidable.byContradiction fun bad => good (Or.inr bad)
    · exact Decidable.byContradiction fun bad => good (Or.inl bad)

theorem exact_call (b : Body) (id : ObjectId) (h : Heap S) (room : s.length ≤ ArraySearch.limit)
    (hit : At s q i) :
    (methods id b).conversion.call h (.object id) .undef ((job id s q).args i) =
      some (.normal (.primitive (.text (expand s q i b.template))),h) := by
  have no : ¬(Value.object id ≠ .object id ∨ Value.undef ≠ .undef) :=
    fun bad => bad.elim (fun h => h rfl) (fun h => h rfl)
  have value : runBody b ((job id s q).args i) = some (expand s q i b.template) := by
    rw [Functional.Job.args,job,runBody]
    dsimp only
    rw [ArraySearch.length_nat (Nat.le_trans (Occurrence.bounded hit) room),
      ite_eq_left ⟨rfl,hit.1,room⟩,replacement_exact b room hit]
  change invoke id b h _ _ _ = _
  rw [invoke,ite_eq_right no,value]
  rfl

theorem applied (id : ObjectId) (h : Heap S) (room : s.length ≤ ArraySearch.limit)
    (hit : At s q i) (ok : Text.Representable (expand s q i b.template)) :
    Functional.Applied (methods id b) (job id s q) h i (.normal (expand s q i b.template),h) := by
  apply Functional.Applied.returned (exact_call b id h room hit)
  apply Strings.coerce_iff.mp
  change ((if allowed (expand s q i b.template) then
    some (Completion.normal (expand s q i b.template)) else none).map
    fun x => (x,h)) = some (.normal _,h)
  rw [ite_eq_left (allowed_iff.mpr ok)]
  rfl

end JsProof.Objects.LiteralCallback

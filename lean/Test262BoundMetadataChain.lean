import Test262BoundMetadataRealm

/-! Method lookup is separate from bind. Replacing a function's
prototype can remove its inherited bind method. Borrowing the method
from Function.prototype remains possible. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundMetadata
open Objects
open DescriptorScripts (Store State)
abbrev ResultId := Outcome State ObjectId

def Link.owner (i : ObjectId) : Link → ObjectId
  | .member _ => i
  | .borrowed _ => functions

def Link.count : Link → Nat
  | .member n | .borrowed n => n

def applyLink (q : Link) (h : Store) (i : ObjectId) : Option ResultId := do
  let j := q.owner i
  let (.normal (.object f),t) ← get calls h j bindKey (.object j) h.nodes.length | none
  guard (f == intrinsic)
  Objects.BoundMetadata.bind calls i q.count t

def Applied (q : Link) (h : Store) (i : ObjectId) (out : ResultId) : Prop :=
  ∃ t, Get calls h (q.owner i) bindKey (.object (q.owner i)) h.nodes.length
      (.normal (.object intrinsic),t) ∧
    Objects.BoundMetadata.Bound calls i q.count t out

theorem applied_iff {q : Link} {h : Store} {i : ObjectId} {out : ResultId} :
    applyLink q h i = some out ↔ Applied q h i out := by
  constructor
  · intro ok
    obtain ⟨⟨tag,t⟩,read,next⟩ := Assign.bind_some_iff.mp ok
    cases tag with
    | normal v =>
      cases v with
      | object f =>
        obtain ⟨same,done⟩ := DescriptorScripts.guard_then.mp next
        have eq := Nat.eq_of_beq_eq_true same
        subst f
        exact ⟨t,Objects.get_iff.mpr read,Objects.BoundMetadata.bind_iff.mp done⟩
      | _ => cases next
    | _ => cases next
  · rintro ⟨t,read,ok⟩
    exact Assign.bind_some_iff.mpr ⟨_,Objects.get_iff.mp read,Objects.BoundMetadata.bind_iff.mpr ok⟩

def follow : List Link → ObjectId → Store → Option ResultId
  | [],i,h => some (.normal i,h)
  | q::qs,i,h => Outcome.after (applyLink q h i) (follow qs)

def Followed : List Link → ObjectId → Store → ResultId → Prop
  | [],i,h,out => out = (.normal i,h)
  | q::qs,i,h,out => Outcome.Follows (Applied q h i) (Followed qs) out

theorem follow_iff {chain : List Link} {h : Store} {i : ObjectId} {out : ResultId} :
    follow chain i h = some out ↔ Followed chain i h out := by
  induction chain generalizing i h with
  | nil => exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩
  | cons _ _ ih => exact Outcome.after_iff (fun _ => applied_iff) (fun _ _ => ih)

def issue (h : Store) (r : Request) : Option ResultId := do
  let i ← resolve h r.name
  follow r.chain i h

def Issued (h : Store) (r : Request) (out : ResultId) :=
  ∃ i, resolve h r.name = some i ∧ Followed r.chain i h out

theorem issue_iff {h : Store} {r : Request} {out : ResultId} :
    issue h r = some out ↔ Issued h r out := by
  refine Assign.bind_some_iff.trans ?_
  exact exists_congr fun _ => and_congr Iff.rfl follow_iff

end JsProof.Test262.BoundMetadata

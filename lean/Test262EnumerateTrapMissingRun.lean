import Test262EnumerateTrapMissingRealm

/-! Reflect.ownKeys copies the reported key into a separate array.
Object.getOwnPropertyDescriptor and Object.getOwnPropertyDescriptors
independently request the descriptor. The final "in" test uses the
ordinary result's whole modeled prototype chain. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.EnumerateTrapMissing
open Objects Values DescriptorScripts
open Objects.Enumerate (Created Enumerates ResultArray create)

structure Item where
  key : Text
  different : Bool
  branded : Bool
  missing : Bool
  present : Bool
  deriving Lean.ToExpr, Repr

abbrev Program := List Item

def compared (h : Store) (i a : ObjectId) (k : Key) : Bool :=
  match atKey h i k,atKey h a k with
  | some (.normal x,_),some (.normal y,_) => Test262.Properties.same x y
  | _,_ => false

theorem compared_values {h i a k} (ok : compared h i a k = true) :
    ∃ x t y u, atKey h i k = some (.normal x,t) ∧ atKey h a k = some (.normal y,u) ∧
      Test262.Properties.same x y = true := by
  unfold compared at ok
  split at ok
  · rename_i x t y u first last
    exact ⟨x,t,y,u,first,last,ok⟩
  · cases ok

def confirms (x : Item) (h : Store) (i a : ObjectId) : Bool :=
  decide ((i != a) = x.different) && decide (h.extra.arrays.contains i = x.branded) &&
    compared h i a Assign.lengthKey && compared h i a (Assign.indexKey 0)

def execute (x : Item) : Option Unit := do
  let (a,h) ← create factory initial [.primitive (.text x.key)]
  let out ← Objects.Enumerate.run (ops a) h .reflect (.object proxy)
  let .normal i := out.result | none
  guard (confirms x out.heap i a)
  let (.normal d,t) ← (ops a).base.own out.heap proxy (.string x.key) | none
  guard (decide (d.isNone = x.missing))
  let (.normal map,u) ← OwnDescriptors.Effects.run (ops a).base attributes root t proxy | none
  let seen ← search u map (.string x.key) u.nodes.length
  guard (decide (seen.isSome = x.present))
  return ()

def VerifiedItem (x : Item) : Prop :=
  ∃ a h out i d t dest u seen,
    Created factory initial [.primitive (.text x.key)] a h ∧
    Enumerates (ops a) h .reflect (.object proxy) out ∧ out.result = .normal i ∧
    ResultArray (ops a) out i ∧ confirms x out.heap i a = true ∧
    (ops a).base.own out.heap proxy (.string x.key) = some (.normal d,t) ∧
    d.isNone = x.missing ∧
    OwnDescriptors.Effects.Mapped (ops a).base attributes root t proxy (.normal dest,u) ∧
    Search u dest (.string x.key) u.nodes.length seen ∧ seen.isSome = x.present

theorem verified_item {x} (ok : execute x = some ()) : VerifiedItem x := by
  unfold execute at ok
  obtain ⟨⟨a,h⟩,array,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨out,run,after⟩ := Assign.bind_some_iff.mp more
  cases result : out.result with
  | normal i =>
    rw [result] at after
    obtain ⟨checks,left⟩ := guard_then.mp after
    obtain ⟨⟨desc,t⟩,own,right⟩ := Assign.bind_some_iff.mp left
    cases desc with
    | normal d =>
      obtain ⟨absent,request⟩ := guard_then.mp right
      obtain ⟨⟨mapped,u⟩,built,member⟩ := Assign.bind_some_iff.mp request
      cases mapped with
      | normal dest =>
        obtain ⟨seen,search,last⟩ := Assign.bind_some_iff.mp member
        obtain ⟨present,_⟩ := guard_then.mp last
        have done := Objects.Enumerate.run_iff.mp run
        exact ⟨a,h,out,i,d,t,dest,u,seen,Objects.Enumerate.created array,
          done,result,done.array result,checks,own,of_decide_eq_true absent,
          OwnDescriptors.Effects.run_iff.mp built,search_iff.mpr search,of_decide_eq_true present⟩
      | _ => cases member
    | _ => cases right
  | _ => rw [result] at after; cases after

def check : Program → Bool
  | [x] => (execute x).isSome
  | _ => false

def Verified (p : Program) : Prop := ∃ x, p = [x] ∧ VerifiedItem x

theorem verified {p} (ok : check p = true) : Verified p := by
  cases p with
  | nil => cases ok
  | cons x xs =>
    cases xs with
    | cons => cases ok
    | nil =>
      rw [check] at ok
      cases ran : execute x with
      | none => rw [ran] at ok; cases ok
      | some v => cases v; exact ⟨x,rfl,verified_item ran⟩

end JsProof.Test262.EnumerateTrapMissing

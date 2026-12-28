import Test262RegExpCellSetup

/-! An inline receiver always creates a fresh object. A named
receiver must use the same compiled matcher as the last assignment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCell
open Objects
open RegExpSetSite (Language Literal Entered createRx entered)

variable {α : Type} {m : Language α}

def target (m : Language α) (r : Frame α) (name : Option String) :
    Option Literal → Option (α × ObjectId × Frame α)
  | none => do
    let (p,i) ← resolve r name
    return (p,i,r)
  | some x => do
    let (p,i,u) ← createRx m r.realm x
    return (p,i,⟨u,r.current⟩)

inductive Target (m : Language α) (r : Frame α) (name : Option String) :
    Option Literal → α → ObjectId → Frame α → Prop
  | binding : Resolved r name p i → Target m r name none p i r
  | inline : Entered m r.realm x p i u → Target m r name (some x) p i ⟨u,r.current⟩

theorem targeted (ok : target m r name x = some (p,i,t)) : Target m r name x p i t := by
  cases x with
  | none =>
    obtain ⟨⟨_,_⟩,ref,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .binding (resolved ref)
  | some x =>
    obtain ⟨⟨_,_,_⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .inline (entered made)

theorem Target.kept (ok : Target m r name x p i t) : t.current = r.current := by
  cases ok <;> rfl

end JsProof.Test262.RegExpCell

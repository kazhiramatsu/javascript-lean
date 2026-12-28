import Test262RegExpPassageBindings

/-! Hoist in source order. Then evaluate the initializers for the
subject, target, regular expression and counter in that order.
The result binding still contains undefined on first entry. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPassage
open Objects
open Values (Text)
open TopLevel (Env globalWrite)
open RegExpSweep (declare start vacant Declared declared vacant_bound Written text num)

def Vars.keys (a : Vars) := [a.x.s,a.y,a.x.r,a.x.k,a.z]

def fresh (a : Vars) :=
  match declare a.keys start with
  | none => false
  | some e =>
    decide (a.x.s ≠ a.x.r ∧ a.x.s ≠ a.x.k ∧ a.x.r ≠ a.x.k ∧ a.y ≠ a.z ∧
      a.y ≠ a.x.s ∧ a.y ≠ a.x.r ∧ a.y ≠ a.x.k ∧
      a.z ≠ a.x.s ∧ a.z ≠ a.x.r ∧ a.z ≠ a.x.k) &&
    vacant e a.x.s && vacant e a.y && vacant e a.x.r && vacant e a.x.k && vacant e a.z

def Setup (a : Vars) (s : Text) (i target : Nat) (e : Env) :=
  ∃ d f g j, Declared a.keys start d ∧ Written d a.x.s (text s) f ∧
    Written f a.y (num target) g ∧ Written g a.x.r (.object i) j ∧
    Written j a.x.k (num 0) e ∧ Cells a s i target 0 e .undef

theorem setup (ok : fresh a = true) (s : Text) (i target : Nat) :
    ∃ e, Setup a s i target e := by
  unfold fresh at ok
  split at ok
  next => cases ok
  next e made =>
    obtain ⟨rest,result⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨rest,counter⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨rest,receiver⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨rest,want⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨test,input⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨sr,sk,rk,yz,ys,yr,yk,zs,zr,zk⟩ := of_decide_eq_true test
    obtain ⟨saveS,s0⟩ := (vacant_bound input).write (text s)
    obtain ⟨saveY,y0⟩ := ((vacant_bound want).keep ys (text s)).write (num target)
    obtain ⟨saveR,r0⟩ := (((vacant_bound receiver).keep (Ne.symm sr) (text s)).keep
      (Ne.symm yr) (num target)).write (.object i)
    obtain ⟨saveK,k0⟩ := ((((vacant_bound counter).keep (Ne.symm sk) (text s)).keep
      (Ne.symm yk) (num target)).keep (Ne.symm rk) (.object i)).write (num 0)
    have z0 := ((((vacant_bound result).keep zs (text s)).keep (Ne.symm yz) (num target)).keep
      zr (.object i)).keep zk (num 0)
    exact ⟨_,_,_,_,_,declared made,saveS,saveY,saveR,saveK,
      ⟨⟨sr,sk,rk⟩,((s0.keep (Ne.symm ys) _).keep sr _).keep sk _,r0.keep rk _,k0⟩,
      (y0.keep yr _).keep yk _,z0,yz,⟨ys,yr,yk⟩,zs,zr,zk⟩

end JsProof.Test262.RegExpPassage

import ObjectIntlDateUpdateWrite
import Test262IntlDateCollapseRealm

/-!
Retain the same two receiver identities across the write, the valid continuation and the TimeClip failure. Both endpoints are converted even when the updated first Date stores NaN.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateUpdate
open Values Objects


open IntlDateKind (brand)
open IntlDateCollapse (hooks Measured)
open Intl.DateUpdate (Sample updated Executed Readings executed success outside)
open Intl.Endpoints (Converted)
open Dates (Epoch)

def start (parts : Bool) (s : Sample) := IntlDateCollapse.both parts s.x s.y
def finish (parts : Bool) (s : Sample) := updated (start parts s) 16 s

structure Initial (parts : Bool) (s : Sample) : Prop where
  first : (IntlDateString.initial parts).heap.node 16 = none
  second : (IntlDateCollapse.first parts s.x).heap.node 17 = none
  left : (start parts s).heap.node 16 = some {prototype:=some 13}
  right : (start parts s).heap.node 17 = some {prototype:=some 13}
  effect : Executed (start parts s) 16 17 s

theorem initial {s : Sample} (ok : Readings s) (parts) : Initial parts s := by
  have pair := IntlDateCollapse.measured parts s.x s.y
  exact ⟨rfl,rfl,rfl,rfl,executed ok (by decide) pair.first.1 pair.second.1⟩

def post (parts : Bool) (s : Sample) (e : Epoch) :=
  (start parts s).put 16 e

theorem kept (parts : Bool) (s : Sample) (n : Int) :
    IntlDateCollapse.Pair (post parts s (.finite n)) n s.y := by
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩⟩
  all_goals intro kind;cases kind <;> exact Strings.coerce_iff.mp rfl

theorem changed {s : Sample} (bound : (Epoch.finite s.after).Valid) (parts) :
    IntlDateCollapse.Pair (finish parts s) s.after s.y := by
  change IntlDateCollapse.Pair (post parts s s.edited) _ _
  rw [success bound]; exact kept _ _ _

structure Failed (parts : Bool) (s : Sample) : Prop where
  invalid : (finish parts s).internal 16 = some .invalid
  error : let w := finish parts s
          Intl.DateClip.pair brand 11 (hooks w) 12 w.heap (.object 16) (.object 17) parts =
            some (.throwValue (.object 18),(w.heap.allocate {prototype:=some 12}).2)
  fresh : (finish parts s).heap.node 18 = none
  created : ((finish parts s).heap.allocate {prototype:=some 12}).2.node 18 =
    some {prototype:=some 12}

theorem failed {s : Sample} (bound : ¬ (Epoch.finite s.after).Valid) (parts) :
    Failed parts s := by
  have stored : finish parts s = post parts s .invalid :=
    congrArg (post parts s) (outside bound)
  refine ⟨?_,?_,rfl,rfl⟩
  · rw [stored]; rfl
  · rw [stored]
    let w := post parts s .invalid
    have left : Converted (Intl.DateClip.method parts) (hooks w) w.heap (.object 16)
        (.normal (.instant .nan),w.heap) := by
      cases parts <;> exact Strings.coerce_iff.mp rfl
    have right : Measured w 17 s.y := by
      refine ⟨rfl,?_⟩
      intro kind
      cases kind <;> exact Strings.coerce_iff.mp rfl
    have slot : brand 11 Intl.Service.dateTime.name = true := rfl
    dsimp only
    rw [Intl.DateClip.pair,Intl.DateString.ordered slot (x:=.object 16) (y:=.object 17)
      rfl left (right.2 parts)]
    rfl

end JsProof.Test262.IntlDateUpdate

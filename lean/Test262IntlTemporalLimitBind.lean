import Test262IntlTemporalLimitArguments

/-!
Allocation over an arbitrary initial realm. A two-ended range preserves
the first object across the second allocation and forwards both identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalLimit
open Values (Text Number)
open Objects


open Intl.TemporalLimit
open Intl.Options (ascii)
open IntlTemporalEra (Form)

open Temporal (World)
open IntlTemporalEra (Proto Slot Enter enter preserved)
open Intl.DateKind (Converted)

structure Made (p : Proto) (c : Option Calendar) (s : Shape) (high : Bool)
    (w : World Unit) (i : ObjectId) (u : World Unit) : Prop where
  args : Arguments c s high
  alloc : w.create p (payload s high) = some (i,u)
  created : w.Created p (payload s high) i u
  live : Slot (.plain s.shape) u i
  dispatch : ∀ ops, Converted u.slots ops u.heap (.object i) (.object i) u.heap

theorem make (p c s high w) : ∃ i u, Made p c s high w i u := by
  obtain ⟨i,u,alloc,fresh⟩ := World.created w p (unclipped s high).valid
  have live : Slot (.plain s.shape) u i := ⟨_,fresh.2.2.2.1,(unclipped s high).kind⟩
  exact ⟨_,_,ready ..,alloc,fresh,live,preserved live⟩

def Pair (c s) :=
  ∀ p w, ∃ i t j u, Made p c s false w i t ∧ Made p c s true t j u ∧
    i ≠ j ∧ u.internal i = some (payload s false) ∧ w.extendsHeap u ∧
    ns s false < ns s true ∧ Enter u i j

theorem combined (c s) : Pair c s := by
  intro p w
  obtain ⟨i,t,one⟩ := make p c s false w
  obtain ⟨j,u,two⟩ := make p c s true t
  have a := one.created
  have b := two.created
  have node := a.2.2.1
  have old := ((b.2.2.2.2.2.2.2 i _ node).2).trans a.2.2.2.1
  have live : Slot (.plain s.shape) u i := ⟨_,old,(unclipped s false).kind⟩
  have distinct : i ≠ j := by
    intro eq
    rw [eq,b.2.1] at node
    cases node
  exact ⟨i,t,j,u,one,two,distinct,old,World.append a.2.2.2.2.2.2 b.2.2.2.2.2.2,
    chronological s,enter live two.live⟩

end JsProof.Test262.IntlTemporalLimit

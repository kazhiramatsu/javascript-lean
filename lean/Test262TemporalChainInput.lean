import Test262TemporalChainRow

/-!
Neither Object.entries nor an earlier loop body can substitute a
different input bag. Each subsequent call reads the stored values after
all intervening allocations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalChain
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (V key str ascii)
open TemporalMerge (Params Expected Calendars Live At put Prepared property origin allocated Observed)
open TemporalDay (Host Extension same grow)

open TopLevel (Env)

inductive Extra (r : Host) (p : Params) (w : World S) :
    Option Fields → Option ObjectId → World S → Prop where
  | none : Extra r p w none none w
  | some (made : Prepared r.base w (origin p f) i t) : Extra r p w (some f) (some i) t

inductive Stored (r : Host) (p : Params) (w : World S) : Option Fields → Option ObjectId → Prop where
  | none : Stored r p w none none
  | some (bag : Bag r p f i w) : Stored r p w (some f) (some i)

variable {S : Type} {p : Params} {r : Host} {w u t : World S} {prog : Program}
  {f : Option Fields} {b : Option ObjectId}

theorem extra (live : Live r p w) (f : Option Fields) :
    ∃ b u, Extra r p w f b u ∧ Stored r p u f b ∧ w.extendsHeap u := by
  cases f with
  | none => exact ⟨none,w,.none,.none,World.unchanged _⟩
  | some f =>
    obtain ⟨i,u,prep⟩ := TemporalMerge.prepare live.clean (origin p f)
    exact ⟨some i,u,.some prep,.some prep.stored,prep.kept⟩

theorem Stored.keep (stored : Stored r p w f b) (ext : w.extendsHeap u) :
    Stored r p u f b := by
  cases stored with
  | none => exact .none
  | some h => exact .some (TemporalTypes.Stored.preserved h ext)

structure Input (r : Host) (prog : Program) (w : World S) (i a : ObjectId)
    (b : Option ObjectId) (t : World S) : Prop where
  literal : ∃ v u z, Prepared r.base w (origin prog.params prog.first) a v ∧
    Extra r prog.params v prog.other b u ∧ i = u.heap.nodes.length ∧
    z = u.push (table r a b) none ∧ Entries r z i a b t
  tableAt : t.heap.node i = some (table r a b)
  first : Bag r prog.params prog.first a t
  other : Stored r prog.params t prog.other b
  kept : w.extendsHeap t

theorem input (live : Live r prog.params w) : ∃ i a b t, Input r prog w i a b t := by
  obtain ⟨a,v,prep⟩ := TemporalMerge.prepare live.clean (origin prog.params prog.first)
  obtain ⟨b,u,second,stored,vu⟩ := extra (live.keep prep.kept) prog.other
  obtain ⟨_,node,_,uz⟩ := World.push_state u (table r a b) none
  obtain ⟨t,read,zt⟩ := entries node
  let ut := World.append uz zt
  let vt := World.append vu ut
  exact ⟨_,a,b,t,⟨_,_,_,prep,second,rfl,rfl,read⟩,(zt.2 _ _ node).1,
    prep.stored.preserved vt,stored.keep ut,World.append prep.kept vt⟩

end JsProof.Test262.TemporalChain

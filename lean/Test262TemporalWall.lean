import Test262TemporalWallBlocks

/-!
The modes are values read from the source literal. For each mode
resume every inner array at index zero in the current world, then
continue the outer loop with the side effects of the inner calls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalWall
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

open Values (Text)
open TemporalInvalid (Attempt)
open TemporalOffset (Step Available ArrayLiteral Walk)
open TemporalLimits (Body Group)

variable {S : Type} {r : Realm} {w t : World S} {bs : List Block} {ids : List ObjectId}
  {m : Text} {strict : Bool} {p : Phase} {ps : Program}

def visit (strict : Bool) (r : Realm) (bs : List Block) (ids : List ObjectId) : Step S :=
  fun m w t => Each strict r m w bs ids t

def Phase.Run (strict : Bool) (r : Realm) (w : World S) (p : Phase) (t : World S) : Prop :=
  ∃ ids u j z, Built r w p.blocks ids u ∧ ArrayLiteral r u p.modes j z ∧
    Walk (visit strict r p.blocks ids) j p.modes.length z 0 p.modes t

theorem phase (strict : Bool) (pre : Live r site w) (ok : p.valid = true) :
    ∃ t, p.Run strict r w t ∧ w.extendsHeap t := by
  simp only [Phase.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨size,_⟩,_⟩,small⟩,good⟩ := ok
  obtain ⟨ids,u,built,items,wu⟩ := build r w (bs := p.blocks) small
  obtain ⟨j,z,made,ready,uz⟩ := TemporalOffset.literal r u size
  have wz := World.append wu uz
  have body : ∀ m a, z.extendsHeap a → sections p.blocks m = true →
      ∃ v, visit strict r p.blocks ids m a v ∧ a.extendsHeap v := by
    intro mode a za h
    exact each strict (pre.preserved (World.append wz za)) (items.preserved (World.append uz za)) h
  obtain ⟨t,done,zt⟩ := TemporalOffset.walk _ _ ready body good
  exact ⟨_,⟨ids,u,j,z,built,made,done⟩,World.append wz zt⟩

inductive Executed (strict : Bool) (r : Realm) : World S → Program → World S → Prop where
  | done {u} : Executed strict r u [] u
  | more {p : Phase} {u v z rest} : p.Run strict r u v → Executed strict r v rest z →
      Executed strict r u (p::rest) z

theorem run (strict : Bool) (pre : Live r site w) (ok : ps.all Phase.valid = true) :
    ∃ t, Executed strict r w ps t ∧ w.extendsHeap t := by
  induction ps generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons p rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨v,first,wv⟩ := phase strict pre ok.1
    obtain ⟨t,later,vt⟩ := ih (pre.preserved wv) ok.2
    exact ⟨_,.more first later,World.append wv vt⟩

def Verified (strict : Bool) (ps : Program) :=
  site.target.Listed ∧ ps.isEmpty = false ∧
    ∀ (S : Type) (r : Realm) (w : World S), Live r site w →
      ∃ t, Executed strict r w ps t ∧ w.extendsHeap t

theorem verified (h : check ps = true) (strict : Bool) : Verified strict ps := by
  rw [check,Bool.and_eq_true,Bool.not_eq_true'] at h
  exact ⟨TemporalBuiltin.listed (by decide),h.1,fun _ _ _ pre => run strict pre h.2⟩

theorem realized (h : Verified strict ps) :
    ∃ r, ∃ w t : World Unit, Live r site w ∧ Executed strict r w ps t := by
  have pre := TemporalInvalid.Example.live site
  obtain ⟨_,done,_⟩ := h.2.2 _ _ _ pre
  exact ⟨_,_,_,pre,done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts ps, LexedWith lexAll strict effective ts ∧ parse ts = some ps ∧ Verified strict ps

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some ps)
    (ok : check ps = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,ps,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalWall

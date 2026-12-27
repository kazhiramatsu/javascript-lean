import Test262TemporalTextReceiver

/-!
Project only the slot-bearing values exposed by conversions. The two
argument orders of compare involve two separate method calls. Each must
resolve in the world left by the preceding operations. Primitive results
do not allocate a Temporal object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalText
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

variable {S : Type} {r : Realm} {w t : World S} {p : Program} {e : Example}
  {i : ObjectId} {v : ISO.Reading} {base : Option ISO.Reading} {out : Answers}

def Fresh (r : Realm) (w : World S) (v : ISO.Reading) (t : World S) : Prop :=
  ∃ i, w.create r.prototype v.payload = some (i,t) ∧ w.Created r.prototype v.payload i t

theorem fresh (r : Realm) (w : World S) (ok : v.payload.valid = true) :
    ∃ t, Fresh r w v t ∧ w.extendsHeap t := by
  obtain ⟨i,t,hit,slots⟩ := World.created w r.prototype ok
  exact ⟨t,⟨i,hit,slots⟩,slots.2.2.2.2.2.2⟩

theorem Fresh.readable (h : Fresh r w v t) :
    ∃ i, w.heap.node i = none ∧ Ready r t v.payload.family i ∧ t.internal i = some v.payload := by
  obtain ⟨i,_,slot⟩ := h
  exact ⟨i,slot.2.1,⟨_,slot.2.2.2.1,rfl,slot.1,slot.2.2.1⟩,slot.2.2.2.1⟩

inductive Returned (r : Realm) (w : World S) : ISO.Result → World S → Prop where
  | value {x t} : Fresh r w x t → Returned r w (.value x) t
  | primitive {b} : Returned r w (.equality b) w
  | sign {n} : n = -1 ∨ n = 0 ∨ n = 1 → Returned r w (.comparison n) w

theorem returned (r : Realm) (w : World S) {res : ISO.Result} (ok : res.valid = true) :
    ∃ t, Returned r w res t ∧ w.extendsHeap t := by
  cases res with
  | value x =>
    obtain ⟨t,hit,kept⟩ := fresh r w (v := x) ok
    exact ⟨t,.value hit,kept⟩
  | equality _ => exact ⟨_,.primitive,World.unchanged _⟩
  | comparison n => exact ⟨_,.sign (of_decide_eq_true ok),World.unchanged _⟩

inductive Converted (strict : Bool) (r : Realm) (w : World S) (v : ISO.Reading) :
    Action → Option ISO.Reading → World S → Prop where
  | fromString {f} : Converted strict r w v (.fromString f) none w
  | selfCompare {f m t} : Fresh r w v m → Fresh r m v t →
      Converted strict r w v (.selfCompare f) none t
  | both {f b u a m t} :
      Fresh r w v u → Fresh r u b a → ISO.compareEqual v b = some (.comparison 0) →
      TemporalBuiltin.Resolved strict a.heap r.root r.fn (Site.mk f .compare).target →
      Fresh r a b m → Fresh r m v t → ISO.compareEqual b v = some (.comparison 0) →
      Converted strict r w v (.both f) (some b) t
  | member {f op b t} : Fresh r w v t → Converted strict r w v (.member f op) b t
  | localEquals {n b t} : Fresh r w v t → Converted strict r w v (.localEquals n) b t

theorem converted (strict : Bool) (pre : Live r p.action.site w)
    (proof : Passed p e v base out) {start : World S}
    (entry : Entered r start e i p.action base w) :
    ∃ t, Converted strict r w v p.action base t ∧ w.extendsHeap t := by
  have valid := proof.parsed.valid
  generalize act : p.action = action at entry pre ⊢
  cases entry with
  | fromString => exact ⟨_,.fromString,World.unchanged _⟩
  | selfCompare =>
    obtain ⟨u,one,x⟩ := fresh r w valid
    obtain ⟨t,two,y⟩ := fresh r u valid
    exact ⟨_,.selfCompare one two,World.append x y⟩
  | both present =>
    obtain ⟨payload,rfl,_,_⟩ := present
    let b : ISO.Reading := ⟨payload,.utc⟩
    have same : v.payload = b.payload := (proof.both act).1
    have other : b.payload.valid = true := by rw [← same]; exact valid
    obtain ⟨u,one,x⟩ := fresh r w valid
    obtain ⟨a,two,y⟩ := fresh r u other
    obtain ⟨m,three,z⟩ := fresh r a other
    obtain ⟨t,four,last⟩ := fresh r m valid
    have kept := World.append x y
    exact ⟨_,.both one two (ISO.comparison_iff.mpr ⟨same,rfl⟩)
        ((pre.preserved kept).resolved strict) three four (ISO.comparison_iff.mpr ⟨same.symm,rfl⟩),
      World.append kept (World.append z last)⟩
  | member _ _ =>
    obtain ⟨t,made,kept⟩ := fresh r w valid
    exact ⟨_,.member made,kept⟩
  | localEquals _ _ _ _ _ =>
    obtain ⟨t,made,kept⟩ := fresh r w valid
    exact ⟨_,.localEquals made,kept⟩

end JsProof.Test262.TemporalText

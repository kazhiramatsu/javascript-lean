import Test262TemporalTextArray

/-!
Named objects retain their constructor coordinates. A local ZonedDateTime
is freshly allocated on each callback. A property bag is allocated only
for the PlainDate operation whose argument is a record.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalText
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

variable {S : Type} {r : Realm} {w t : World S} {p : Program} {e : Example}
  {i : ObjectId} {v : ISO.Reading} {base : Option ISO.Reading} {out : Answers}

def Existing (r : Realm) (w : World S) (f : Family) (i : ObjectId)
    (b : Option ISO.Reading) : Prop :=
  ∃ v, b = some ⟨v,.utc⟩ ∧ Ready r w f i ∧ w.internal i = some v

theorem Stored.existing (s : Stored r w p i) (uses : p.binding.isSome = true)
    (hit : declared p.binding = some base) : Existing r w p.action.site.family i base := by
  cases entry : p.binding with
  | none => rw [entry] at uses; cases uses
  | some b =>
    have ok := s.checked
    rw [entry] at ok hit
    have ready : Ready r w p.action.site.family i := s.ready (by rw [entry]; exact ok)
    have data := s.value b entry
    obtain ⟨v,slot,_⟩ := id ready
    rw [declared,← data,slot,Option.map_some] at hit
    exact ⟨v,(Option.some.inj hit).symm,ready,slot⟩

inductive Entered (r : Realm) (w : World S) (e : Example) (i : ObjectId) :
    Action → Option ISO.Reading → World S → Prop where
  | fromString {f} : Entered r w e i (.fromString f) none w
  | selfCompare {f} : Entered r w e i (.selfCompare f) none w
  | both {f b} : Existing r w f i b → Entered r w e i (.both f) b w
  | member {f op b t} : Existing r w f i b →
      TemporalInvalid.Invoked r ⟨f,op⟩ i e.arg w (memberCall op) t →
      Entered r w e i (.member f op) b t
  | localEquals {n id z j t} :
      e.zone = some id → ISO.zeroZone id = some z →
      w.create r.prototype (.zonedUTC n) = some (j,t) →
      w.Created r.prototype (.zonedUTC n) j t →
      TemporalInvalid.Invoked r ⟨.zonedDateTime,.equals⟩ j e.arg t .receiver t →
      Entered r w e i (.localEquals n) (some ⟨.zonedUTC n,z⟩) t

theorem localEntry {n : Int} (i : ObjectId)
    (live : Live r ⟨.zonedDateTime,.equals⟩ w) (hit : localReceiver n e = some base) :
    ∃ t, Entered r w e i (.localEquals n) base t ∧ w.extendsHeap t := by
  unfold localReceiver at hit
  split at hit <;> try cases hit
  next id zone =>
    split at hit <;> try cases hit
    next z found =>
      split at hit <;> try cases hit
      next valid =>
        obtain ⟨j,t,run,done⟩ := World.created w r.prototype (v := .zonedUTC n) valid
        have kept := done.2.2.2.2.2.2
        have ready : Ready r t (Site.mk .zonedDateTime .equals).family j :=
          ⟨_,done.2.2.2.1,rfl,valid,done.2.2.1⟩
        exact ⟨_,.localEquals zone found run done
          (.receiver rfl (by decide) (ready.method (live.preserved kept) rfl)
            (TemporalInvalid.enters ready _)),kept⟩

theorem entered (s : Stored r w p i) (live : Live r p.action.site w)
    (uses : p.action.bound = p.binding.isSome) (ok : callable p = true)
    (hit : receiver p e = some base) :
    ∃ t, Entered r w e i p.action base t ∧ w.extendsHeap t := by
  unfold callable at ok
  unfold receiver at hit
  cases act : p.action with
  | fromString f =>
    rw [act] at uses hit
    cases entry : p.binding with
    | some b => rw [entry] at uses; cases uses
    | none => rw [entry] at hit; cases hit; exact ⟨_,.fromString,World.unchanged _⟩
  | selfCompare f =>
    rw [act] at uses hit
    cases entry : p.binding with
    | some b => rw [entry] at uses; cases uses
    | none => rw [entry] at hit; cases hit; exact ⟨_,.selfCompare,World.unchanged _⟩
  | both f =>
    rw [act] at uses hit
    have existing := s.existing uses.symm hit
    rw [act] at existing
    exact ⟨_,.both existing,World.unchanged _⟩
  | member f op =>
    rw [act] at uses hit ok live
    have existing := s.existing uses.symm hit
    have shared := s.ready
    rw [act] at existing shared
    obtain ⟨t,inv,pres⟩ := TemporalInvalid.invoked e.arg (a := memberCall op) live shared ok
    exact ⟨t,.member existing inv,pres⟩
  | localEquals n =>
    rw [act] at live hit
    exact localEntry i live hit

end JsProof.Test262.TemporalText

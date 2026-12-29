import Test262TemporalAliasRun

/-!
Check the assertions in any clean projected realm with the registered
Temporal built-ins and the specified calendar provider. Each proof is
bound to the complete source, including the strict-mode prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalAlias
open Objects Objects.Temporal Objects.Temporal.Alias
open Values (Text)

structure ReadyRealm (r : Realm) {S : Type} (w : Snapshot S) : Prop where
  clean : TemporalTypes.Clean r w.world
  array : ∃ o, w.world.heap.node r.arrayProto = some o
  prototypes : ∀ f, ∃ o, w.world.heap.node (r.prototype f) = some o

theorem ReadyRealm.keep {S : Type} {r : Realm} {w t : Snapshot S}
    (h : ReadyRealm r w) (keeps : Extend w t) : ReadyRealm r t := by
  obtain ⟨o,node⟩ := h.array
  refine ⟨h.clean.preserved keeps.1,⟨o,(keeps.1.2 _ _ node).1⟩,?_⟩
  intro f
  obtain ⟨v,hit⟩ := h.prototypes f
  exact ⟨v,(keeps.1.2 _ _ hit).1⟩

def Verified (strict : Bool) (p : Program) : Prop :=
  ∀ (S : Type) (r : Realm) (g : Object) (w : Snapshot S),
    g.own resultKey = none → g.extensible → ReadyRealm r w →
    ∃ t, Runs strict r g w p t ∧ Extend w t

theorem verified {p : Program} (ok : check p) (strict : Bool) : Verified strict p := by
  intro S r g w free ext realm
  have clean := realm.clean
  cases p with
  | direct a id b next =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨x,h1,k1⟩ := someOfAny left
    obtain ⟨y,h2,k2⟩ := someOfAny right
    have one := constructed h1
    have two := constructed h2
    obtain ⟨i,u,s⟩ := Alias.create r.prototype w one.valid
    obtain ⟨j,t,e⟩ := Alias.create r.prototype u two.valid
    exact ⟨_,.direct one s (readID s.toHolds (reported k1)) two e (bound strict g free ext i j)
      (fresh s e) (s.toHolds.keep e.keeps) (readID e.toHolds (reported k2)),s.keeps.trans e.keeps⟩
  | replace q arg id =>
    obtain ⟨x,beginning,h⟩ := someOfAny ok
    obtain ⟨api,calendar⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨c,key,test⟩ := someOfAny calendar
    have initial := constructed beginning
    obtain ⟨i,u,start⟩ := Alias.create r.prototype w initial.valid
    obtain ⟨j,t,finish⟩ := Alias.create (x := {x with calendar := c}) r.prototype u initial.valid
    exact ⟨_,.replace initial start (receiver strict g i) (TemporalBuiltin.listed api)
      (Alias.resolved key) finish (fresh start finish) (start.toHolds.keep finish.keeps)
      (readID finish.toHolds (reported test)),start.keeps.trans finish.keeps⟩
  | fromBoth pair f id =>
    obtain ⟨api,tests⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨x,hit,expected⟩ := someOfAny tests
    have h := shared hit
    have getter := reported expected
    obtain ⟨t,both⟩ := visit clean h
    exact ⟨_,.fromBoth (TemporalBuiltin.listed api) h both getter
      (fun _ _ ready => readID ready getter),both.keeps⟩
  | compareBoth q pair op =>
    obtain ⟨api,tests⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨x,first,tests⟩ := someOfAny tests
    obtain ⟨y,other,eq⟩ := someOfAny tests
    have same : x = y := of_decide_eq_true eq
    cases same
    have initial := constructed first
    have h := shared other
    obtain ⟨i,u,start⟩ := Alias.create r.prototype w initial.valid
    obtain ⟨t,both⟩ := comparePair (clean.preserved start.keeps.1) start.toHolds h op
    exact ⟨_,.compareBoth initial start (receiver strict g i) (TemporalBuiltin.listed api)
      h both,start.keeps.trans both.keeps⟩

/-- Realizability is independent of the conditional argument over clean worlds. -/
theorem realized {strict : Bool} {p : Program} (h : Verified strict p) :
    ∃ (r : Realm) (w t : Snapshot Unit), Runs strict r {} w p t := by
  let r : Realm := {TemporalInvalid.Example.realm with prototype := fun
    | .instant => 4 | .date => 8 | .dateTime => 9 | .duration => 10
    | .time => 11 | .monthDay => 12 | .yearMonth => 13 | .zonedDateTime => 14}
  let w : Snapshot Unit := ⟨⟨⟨[{}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}],()⟩,
    fun _ => none,0⟩,fun _ => none⟩
  have realm : ReadyRealm r w :=
    ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{},rfl⟩,by intro f; cases f <;> exact ⟨{},rfl⟩⟩
  obtain ⟨t,run,_⟩ := h Unit r {} w rfl rfl realm
  exact ⟨r,w,t,run⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll raw comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalAlias

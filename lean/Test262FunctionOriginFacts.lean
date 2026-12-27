import Test262FunctionOriginEffects

/-!
Link selected prototypes and actual named roots, prove distinct host
creation and connect the static realm count to the final execution state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
theorem target_resolved {h : World} {x c v}
    (ok : h.newTarget x = some (c,v)) :
    h.chain x = some c ∧ h.get c.name = some (.actor c.realm v) ∧ RealmOf c c.realm := by
  rw [World.newTarget] at ok
  obtain ⟨chain,root,ok⟩ := unpack ok
  obtain ⟨item,found,ok⟩ := unpack ok
  cases item with
  | actor r value =>
    obtain ⟨_,same,ok⟩ := unpack ok
    cases ok
    have home : r = c.realm := Nat.eq_of_beq_eq_true (guarded same)
    subst r
    exact ⟨root,found,realm_iff.mp rfl⟩
  | _ => cases ok

def Produced (creator : RealmId) (base : Brand) (code : Body) (parent : Link) :
    Role → Prop
  | .product p => p = parent ∧ code = .empty
  | .factory f => f.parent = parent ∧ f.creator = creator ∧ f.body = code ∧
      f.kind.base = base ∧ f.parentOfPrototype = some (.intrinsic creator f.kind.instanceBase)
  | _ => False

theorem produced {r c v code b q} (ok : construct r c v code b = some q) :
    Produced r b code (c.choose v b) q := by
  cases b <;> cases code <;> cases ok <;>
    first | exact ⟨rfl,rfl⟩ | exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem reflected {h : World} {ref body actor result} (ok : h.reflect ref body actor = some result) :
    ∃ r b c v parent, h.constructorRef ref = some (r,b) ∧
      h.chain actor = some c ∧ h.get c.name = some (.actor c.realm v) ∧
      Select c v b parent ∧ Produced r b body parent result := by
  rw [World.reflect] at ok
  obtain ⟨⟨r,b⟩,ctor,ok⟩ := unpack ok
  obtain ⟨⟨c,v⟩,target,ok⟩ := unpack ok
  obtain ⟨chain,root,_⟩ := target_resolved target
  exact ⟨r,b,c,v,_,ctor,chain,root,select_iff.mp rfl,produced ok⟩

theorem declared_reflect {h x ref body actor t}
    (ok : Step h (.declare x (.reflect ref body actor)) ([],t)) :
    h.get x = none ∧ t.counters = h.counters ∧
    ∃ r b c v parent result, h.constructorRef ref = some (r,b) ∧
      h.chain actor = some c ∧ h.get c.name = some (.actor c.realm v) ∧
      Select c v b parent ∧ Produced r b body parent result ∧ t.get x = some result := by
  cases ok with
  | declare hit =>
    obtain ⟨untouched,miss,result,made,present⟩ := created_no_effect hit
    obtain ⟨r,b,c,v,parent,creator,chain,root,selected,stored⟩ := reflected made
    exact ⟨miss,untouched,r,b,c,v,parent,result,creator,chain,root,selected,stored,present⟩

theorem host_fresh {h x t} (ok : Step h (.declare x .realm) ([],t)) :
    t.count = h.count + 1 ∧ t.get x = some (.realm (h.count+1)) := by
  cases ok with
  | declare hit =>
    rw [World.declare] at hit
    obtain ⟨_,_,hit⟩ := unpack hit
    obtain ⟨q,created,hit⟩ := unpack hit
    cases created
    cases hit
    exact ⟨rfl,by
      change lookupName x ((x,.realm (h.count+1))::h.env) = _
      rw [lookupName,ite_eq_left rfl]⟩

theorem Step.hosts {s c es t} (ok : Step s c (es,t)) :
    t.count = s.count + (if c.creates then 1 else 0) := by
  cases ok with
  | @declare x q t hit =>
    rw [World.declare] at hit
    obtain ⟨_,_,hit⟩ := unpack hit
    obtain ⟨_,_,hit⟩ := unpack hit
    cases hit
    cases q <;> rfl
  | replace hit =>
    rw [World.replace] at hit
    obtain ⟨q,_,hit⟩ := unpack hit
    cases q <;> cases hit <;> rfl
  | begin hit =>
    rw [World.begin] at hit
    obtain ⟨_,_,hit⟩ := unpack hit
    cases hit; rfl
  | invoke hit =>
    rw [World.invoke] at hit
    obtain ⟨q,_,hit⟩ := unpack hit
    cases q
    case reserve =>
      obtain ⟨_,_,hit⟩ := unpack hit
      cases hit; rfl
    all_goals cases hit
  | resume hit =>
    rw [World.resume] at hit
    obtain ⟨q,_,hit⟩ := unpack hit
    cases q
    case iterator =>
      obtain ⟨⟨_,_⟩,_,hit⟩ := unpack hit
      cases hit; rfl
    all_goals cases hit
  | parent | instanceOf | counter => rfl

theorem Ran.hosts {s cs es t} (ok : Ran s cs (es,t)) :
    t.count = s.count + (cs.filter Command.creates).length := by
  suffices ∀ {out}, Ran s cs out → out.2.count =
      s.count + (cs.filter Command.creates).length from this ok
  clear ok
  intro out run
  induction run with
  | done => rfl
  | @more h c es s cs tail t head _ ih =>
    change t.count = _
    change t.count = _ at ih
    rw [ih,head.hosts,List.filter_cons]
    cases c.creates with
    | false => rfl
    | true =>
      change h.count + 1 + (cs.filter Command.creates).length =
        h.count + ((cs.filter Command.creates).length + 1)
      rw [Nat.add_assoc,Nat.add_comm 1]

theorem success_hosts {p : Program} {n} (ok : p.Success n) :
    ∃ es t, p.run = some (es,t) ∧ t.count = n ∧
      es.length = (p.commands.filter Command.observes).length := by
  obtain ⟨size,_,es,t,run,coverage⟩ := ok
  refine ⟨es,t,execute_iff.mpr run,?_,coverage⟩
  rw [run.hosts,size]
  exact Nat.zero_add _
end JsProof.Test262.FunctionOrigin

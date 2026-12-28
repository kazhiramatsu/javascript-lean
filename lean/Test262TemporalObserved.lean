import Test262TemporalObservedSetup

/-!
The first RangeError belongs to the original realm. The proxy records
every option Get and every conversion before it is raised. Check the
exception constructor and compare against the array read from source.
A concrete realm witnesses the hypotheses of the universal theorem.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalObserved
open Objects Objects.Temporal
open Objects.Temporal.Observed
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

variable {S : Type} {p : Program} {w t : World S} {r : Realm} {strict : Bool}
  {x y i a d : ObjectId}

def arguments (p : Program) (y i : ObjectId) : List Objects.Value :=
  if p.kind = .difference then [.object y,.object i] else [.object i]

def Copy (r : Realm) (p : Program) (w : World S) (y : ObjectId) (v : World S) :=
  if p.kind = .difference then TemporalInvalid.BeforeString r w y false v else w = v

theorem copy (h : Operands r p w x y) :
    ∃ v, Copy r p w y v ∧ w.extendsHeap v := by
  unfold Copy
  by_cases diff : p.kind = .difference
  · obtain ⟨v,created,later⟩ := TemporalInvalid.before false (h.argument diff)
    exact ⟨v,by rw [ite_eq_left diff]; exact created,later⟩
  · exact ⟨w,by rw [ite_eq_right diff],World.unchanged _⟩

structure Call (strict : Bool) (r : Realm) (p : Program) (w v t : World S)
    (a d i x y : ObjectId) : Prop where
  live : Live r p.site w
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target
  primary : TemporalInvalid.MemberLookup r p.site w x
  enter : TemporalInvalid.Enters p.site w x (arguments p y i)
  convert : Copy r p w y v
  available : Handles p.bag p.labels v a d i
  before : ∃ q log reason, Rejection p.kind p.site.family p.bag q log reason ∧
    unfoldReads p.bag (log.filterMap access) [] = some (results p.bag (log.filterMap access),log) ∧
    agrees (log.map Event.label) p.expected = true
  caught : TemporalInvalid.Caught r v t
  retained : Handles p.bag p.labels t a d i

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) : Prop :=
  ∃ a d i x y u z v, Installed r p.bag p.labels w a d i u ∧
    Made r p u x y z ∧ Operands r p z x y ∧ Call strict r p z v t a d i x y ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (w : World S),
    Live r p.site w → ∃ t, Executed strict r p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have h := checked ok
  refine ⟨h,?_⟩
  intro S r w live
  obtain ⟨a,d,i,u,installed,handles,wu⟩ := install r w p.bag h.size
  obtain ⟨x,y,z,made,ready,uz⟩ := make r u h
  obtain ⟨v,conversion,zv⟩ := copy ready
  have wz := World.append wu uz
  have wv := World.append wz zv
  have current := live.preserved wz
  have visible := handles.later (World.append uz zv)
  obtain ⟨q,events,err,rejected,exactLog⟩ := h.matchLog
  obtain ⟨t,trap,vt⟩ := TemporalInvalid.caught (live.preserved wv)
  have member := ready.receiver.method current h.member
  have enter := TemporalInvalid.enters (s := p.site) ready.receiver (arguments p y i)
  exact ⟨t,a,d,i,x,y,u,z,v,installed,made,ready,
    ⟨current,current.resolved strict,member,enter,conversion,visible,
      ⟨q,events,err,rejected,projection rejected [],agrees_iff.mpr exactLog⟩,
      trap,visible.later vt⟩,World.append wv vt⟩

theorem nonempty (h : Verified strict p) :
    ∃ (r : Realm) (w t : World Unit), Live r p.site w ∧ Executed strict r p w t := by
  have live := TemporalInvalid.Example.live p.site
  obtain ⟨_,done⟩ := h.2 _ _ _ live
  exact ⟨_,_,_,live,done⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalObserved

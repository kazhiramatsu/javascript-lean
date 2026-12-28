import Test262DateMutationCheck

/-!
The proof binds the Script to one date instance through setup, a
nested setTime inside valueOf, the outer write or early return and all
subsequent observations. The prelude initializes the counter to zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateMutation
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateTable (Table Ready)
open DateRealm (Created Holds)
open DateHook (Applied Clean Hook)
open TemporalLex (Tokens lexAll)
open GeneratorMeta (unpack)

def Executed (p : Program) (r : Table) (w : World Nat) : Prop :=
  ∃ init i a b prior j f c input inner outer t,
    Construct p.start init ∧ Created r.realm w init i a ∧ Started r a i p.setup b ∧
    DateBrand.Prepared r.realm b true [.object j] c ∧ Holds r.realm c i prior ∧
    Replaced p.input input ∧ Applied r c i j f p.method input p.answer inner outer t ∧
    t.heap.extra = p.count ∧
    Holds r.realm t i (outer.slot (inner.slot prior)) ∧
    ∀ claim ∈ p.claims, Observed r t i outer.result (outer.slot (inner.slot prior)) claim

def Verified (p : Program) : Prop :=
  p.claims.isEmpty = false ∧ ∀ r w, Ready r w → Clean r w → w.heap.extra = 0 → Executed p r w

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rw [check,decide_eq_true_eq,evaluate] at ok
  obtain ⟨init,initialValue,ok⟩ := unpack ok
  obtain ⟨prior,initialEdit,ok⟩ := unpack ok
  obtain ⟨input,expr,ok⟩ := unpack ok
  obtain ⟨inner,inside,ok⟩ := unpack ok
  obtain ⟨outer,outside,ok⟩ := unpack ok
  obtain ⟨a,claims⟩ := Bool.and_eq_true_iff.mp (Option.some.inj ok)
  obtain ⟨count,nonempty⟩ := Bool.and_eq_true_iff.mp a
  rw [Bool.not_eq_true'] at nonempty
  refine ⟨nonempty,?_⟩
  intro r w ready clean zero
  obtain ⟨i,a,build,created,ra⟩ := DateTable.start ready initialValue
  obtain ⟨b,setup,frame,rb,date⟩ := started ra created.holds initialEdit
  have plain : Clean r b := by
    unfold Clean
    rw [frame]
    exact clean.keep created.extendsOld
  obtain ⟨j,f,c,prepared,hook,pres,rc,obj⟩ := DateHook.prepare rb plain date
  obtain ⟨t,call,rt,final⟩ := DateHook.applied rc obj hook inside outside
  refine ⟨init,i,a,b,prior,j,f,c,input,inner,outer,t,build,created,setup,prepared,obj,
    replaced expr,call,?_,final,?_⟩
  · rw [call.count,pres.1,frame,created.extendsOld.1,zero,Nat.eq_of_beq_eq_true count]
  · intro q occurs
    exact observed rt final ((Values.checked_all _ _).mp claims q occurs)

theorem realized {p : Program} (h : Verified p) :
    ∃ r w, Ready r w ∧ Clean r w ∧ w.heap.extra = 0 ∧ Executed p r w := by
  have live := DateTable.Example.ready 0
  have clean : Clean DateTable.Example.table (DateTable.Example.world 0) :=
    ⟨{},rfl,rfl,rfl⟩
  exact ⟨_,_,live,clean,rfl,h.2 _ _ live clean rfl⟩

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.DateMutation

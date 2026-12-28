import Test262DateFailureRead

/-!
Check the entire Script, including both reads of the same Date object.
The new exception is visible in the final heap, while the clock and
counter remain unchanged. A concrete harness witnesses the preconditions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateFailure
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateTable (Table Ready Read)
open DateRealm (Created Holds)
open DateHook (Hook Clean)
open TemporalLex (Tokens lexAll)

def check (p : Program) :=
  decide (Dates.Input.eval (.millis p.start) = some (.finite p.start)) && p.method.listed &&
  decide (p.values.length < p.method.arity) && p.values.all Epoch.safe && p.count == 0

def suffix (n : Nat) (args : List V) := (List.replicate n args).flatten

def Executed (p : Program) (r : Table) (h : Harness) (w : World Nat) :=
  ∃ i a j f b args c t,
    Construct (.millis p.start) (.finite p.start) ∧
    Created r.realm w (.finite p.start) i a ∧
    Read r a i .getTime (.finite p.start) (.finite p.start) ∧
    DateBrand.Prepared r.realm a true [.object j] b ∧
    DateBrand.Prepared r.realm b (p.later != 0) args c ∧
    DateBrand.Available r.realm (p.later != 0) c args ∧
    Hook r c j f ∧
    Stopped r h c i j f p.method p.values (suffix p.later args) t ∧
    Read r t i .getTime (.finite p.start) (.finite p.start) ∧ t.heap.extra = p.count

def Verified (p : Program) :=
  ∀ r h w, Ready r w → Available h w → Clean r w → w.heap.extra = 0 → Executed p r h w

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨init,listed⟩,pos⟩,safe⟩,count⟩ := ok
  intro r h w pre live clean zero
  obtain ⟨i,a,build,created,ra⟩ := DateTable.start pre (of_decide_eq_true init)
  have x := created.extendsOld
  obtain ⟨j,f,b,first,hook,y,rb,obj⟩ := DateHook.prepare ra (clean.keep x) created.holds
  obtain ⟨args,c,second,z,rest⟩ := DateBrand.prepared r.realm b (p.later != 0)
  have saved : Hook r c j f :=
    ⟨hook.clean.keep z,(z.2 _ _ hook.node).1,(z.2 _ _ hook.fn).1⟩
  obtain ⟨node,slot⟩ := z.2 _ _ obj.node
  have current : Holds r.realm c i (.finite p.start) := ⟨node,slot.trans obj.slot,obj.valid⟩
  have ext := World.append x (World.append y z)
  obtain ⟨t,operation,rt,final⟩ := stopped (rb.preserved z) (live.keep ext) current
    saved listed (of_decide_eq_true pos) safe (suffix p.later args)
  refine ⟨i,a,j,f,b,args,c,t,build,created,DateTable.time ra created.holds,first,second,rest,
    saved,operation,DateTable.time rt final,?_⟩
  rw [operation.count,ext.1,zero,Nat.eq_of_beq_eq_true count]

theorem realized {p : Program} (proof : Verified p) :
    ∃ r h w, Ready r w ∧ Available h w ∧ Clean r w ∧ w.heap.extra = 0 ∧ Executed p r h w := by
  have pre := DateTable.Example.ready 0
  have clean : Clean DateTable.Example.table (DateTable.Example.world 0) := ⟨{},rfl,rfl,rfl⟩
  obtain ⟨h,w,live,ext⟩ := prepare DateTable.Example.table (DateTable.Example.world 0)
  have ready := pre.preserved ext
  exact ⟨_,_,_,ready,live,clean.keep ext,ext.1,proof _ _ _ ready live (clean.keep ext) ext.1⟩

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.DateFailure

import Test262DateBrandCalls

/-!
The closure counter starts at zero in this fragment. The proof covers
every suitable realm, every supplied fresh symbol id, both Script modes
and arbitrary continuations after receiver validation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateBrand
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateRealm (Realm Live Captured)
open TemporalLex (Tokens lexAll)

def Executed (strict : Bool) (p : Program) (r : Realm) (seed : SymbolId) (w : World Nat) : Prop :=
  ∃ args a v b t, Captured r p.method w ∧ Prepared r w p.method.setter args a ∧
    Saved strict r seed a p.symbol v b ∧
    IntrinsicType.typeOf r.calls (.object r.fn) = .primitive (.text p.expected) ∧
    Attempts r p.method v args b p.calls t ∧ w.extendsHeap t ∧ t.heap.extra = p.count

def Verified (strict : Bool) (p : Program) : Prop :=
  p.method.listed = true ∧ p.calls.isEmpty = false ∧
    ∀ r seed w, Live r p.method w → w.heap.extra = 0 → Executed strict p r seed w

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_eq] at ok
  have n : p.count = 0 := Nat.eq_of_beq_eq_true ok.2
  refine ⟨ok.1.1.1,ok.1.1.2,?_⟩
  intro r seed w live zero
  obtain ⟨args,a,init,one,ready⟩ := prepared r w p.method.setter
  obtain ⟨v,b,env,two,ref⟩ := saved strict r seed a p.symbol
  have before := World.append one two
  obtain ⟨t,calls,post⟩ := attempts p.calls (live.preserved before) ref (ready.keep two)
  have kept := World.append before post
  refine ⟨args,a,v,b,t,live.captured,init,env,?_,calls,kept,kept.1.trans (zero.trans n.symm)⟩
  rw [ok.1.2]
  exact live.captured.2.2

theorem realized {p : Program} {strict : Bool} (ok : Verified strict p) :
    ∃ r w, Live r p.method w ∧ Executed strict p r 0 w :=
  ⟨_,_,DateRealm.Example.live _ 0,ok.2.2 _ _ _ (DateRealm.Example.live _ 0) rfl⟩

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.DateBrand

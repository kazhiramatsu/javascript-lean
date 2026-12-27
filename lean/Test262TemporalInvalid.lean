import Test262TemporalInvalidArray

/-!
The proof binds both Script modes to their exact source, captures no
engine results and quantifies over the initial heap and every successful
parse continuation. An example realm witnesses the live-path hypotheses.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalInvalid
open Objects Objects.Temporal

def Executed {S : Type} (strict : Bool) (p : Program) (r : Realm) (w : World S) : Prop :=
  ∃ i a u t, Initialize r w p i a u ∧
    IntrinsicOwn.Reads u.heap a Assign.lengthKey (.primitive (.number (.ofNat p.rows.length))) ∧
    ForEach strict r p i a u 0 p.rows t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) : Prop :=
  p.site.target.Listed ∧ p.site.goal.isSome = true ∧
    p.rows.isEmpty = false ∧ p.attempts.isEmpty = false ∧
    ∀ (S : Type) (r : Realm) (w : World S), Live r p.site w → Executed strict p r w

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨listed,goal⟩,binding⟩,bound⟩,nonempty⟩,called⟩,calls⟩,rows⟩ := ok
  refine ⟨TemporalBuiltin.listed listed,goal,nonempty,called,?_⟩
  intro S r w live
  obtain ⟨i,a,u,init,shared,dense,pres⟩ := initializeWorld (p := p) r w binding bound
  obtain ⟨t,run,kept⟩ := visit (p := p) (a := a) (n := 0) strict (live.preserved pres)
    shared goal calls (fun _ e => (dense _ e).2) rows
  exact ⟨i,a,u,t,init,(dense u (World.unchanged u)).1,run,World.append pres kept⟩

theorem realized {p : Program} {strict : Bool} (ok : Verified strict p) :
    ∃ r, ∃ w : World Unit, Live r p.site w ∧ Executed strict p r w :=
  ⟨_,_,Example.live _,ok.2.2.2.2 _ _ _ (Example.live _)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalInvalid

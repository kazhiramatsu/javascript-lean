import Test262TemporalTextRun

/-!
Whole-script theorem for the ISO examples, in ordinary and strict mode.
Each admitted realm supports the complete dense iteration. The concrete
realm rules out vacuous success.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalText
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

def Executed {S : Type} (strict : Bool) (p : Program) (r : Realm) (w : World S) : Prop :=
  ∃ i a u t, Initialize r w p i a u ∧
    IntrinsicOwn.Reads u.heap a Assign.lengthKey (.primitive (.number (.ofNat p.examples.length))) ∧
    ForEach strict r p i a u 0 p.examples t ∧ w.extendsHeap t

structure Verified (helpers strict : Bool) (p : Program) : Prop where
  helper : p.first.usesHelper = helpers
  listed : p.action.site.target.Listed
  goal : p.action.site.goal.isSome = true
  allowed : Allowed p
  nonempty : p.examples.isEmpty = false
  execution : ∀ (S : Type) (r : Realm) (w : World S), Live r p.action.site w → Executed strict p r w

theorem verified {p : Program} {helpers} (ok : check helpers p = true) (strict : Bool) :
    Verified helpers strict p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨helper,listed⟩,goal⟩,aligned⟩,uses⟩,binding⟩,calls⟩,bound⟩,ne⟩,rows⟩ := ok
  have permit : Allowed p := ⟨aligned,uses,calls⟩
  refine ⟨helper,TemporalBuiltin.listed listed,goal,permit,ne,?_⟩
  intro S r w live
  obtain ⟨i,a,u,init,shared,dense,pres⟩ := initializeWorld (p := p) r w binding bound
  obtain ⟨t,run,kept⟩ := visit (p := p) (a := a) (n := 0) strict (live.preserved pres)
    shared permit (fun _ e => (dense _ e).2) rows
  have len := (dense u (World.unchanged u)).1
  rw [List.length_map] at len
  exact ⟨i,a,u,t,init,len,run,World.append pres kept⟩

theorem realized {p : Program} {helpers strict : Bool} (ok : Verified helpers strict p) :
    ∃ r, ∃ w : World Unit, Live r p.action.site w ∧ Executed strict p r w :=
  ⟨_,_,TemporalInvalid.Example.live _,ok.execution _ _ _ (TemporalInvalid.Example.live _)⟩

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified helpers strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helpers p = true) (strict : Bool) : Pass helpers strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalText

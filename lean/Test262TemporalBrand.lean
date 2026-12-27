import Test262TemporalBrandCalls

/-!
A source-bound theorem covers either Script mode, all initial heaps
satisfying the intrinsic path, and all continuations of the captured
operation. Neither an invalid argument list nor a missing binding can
supply the expected TypeError in place of an actual call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalBrand
open Objects Objects.Temporal
open GeneratorMeta (key)
open TemporalLex

def Executed {S : Type} (strict : Bool) (p : Program) (r : Realm) (w : World S) : Prop :=
  ∃ a args b t, Resolved strict r p.site w a ∧ Prepared strict r a p.argument args b ∧
    Attempts r p.site p.argument args b p.receivers t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) : Prop :=
  p.site.Listed ∧ p.receivers.isEmpty = false ∧
    ∀ (S : Type) (r : Realm) (w : World S), Live r p.site w → Executed strict p r w

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨listed ok.1.1.1,ok.1.2,?_⟩
  intro S r w ready
  obtain ⟨a,first⟩ := resolved strict ready
  obtain ⟨args,b,arr,built,load⟩ := prepared strict r a ok.1.1.2
  have pres := World.append first.2.2.2.2.2 built
  obtain ⟨t,run,last⟩ := attempts (ready.bare.preserved pres) load ok.2
  exact ⟨a,args,b,t,first,arr,run,World.append pres last⟩

namespace Example

def position : Family → Nat
  | .instant => 6 | .date => 7 | .time => 8 | .dateTime => 9
  | .yearMonth => 10 | .monthDay => 11 | .zonedDateTime => 12 | .duration => 13

def layout (s : Site) : Realm :=
  ⟨0,4,5,1,fun f => if f = s.owner then 2 else position f,3,fun i => i == 1 || i == 3⟩

def root (s : Site) : Object :=
  ({prototype := some 4} : Object).put (key s.owner.name) (.data (.object 1) true false true)

def ctor : Object :=
  ({prototype := some 4} : Object).put (key "prototype") (.data (.object 2) false false false)

def target (s : Site) : Object :=
  ({prototype := some 4} : Object).put (key s.property) (s.field 3)

def world (s : Site) : World Unit :=
  ⟨⟨[root s,ctor,target s,{}, {},{}] ++ List.replicate 8 {prototype := some 4},()⟩,
    fun _ => none,1⟩

theorem live (s : Site) : Live (layout s) s (world s) := by
  have pos : (layout s).prototype s.owner = 2 := by
    change (if s.owner = s.owner then 2 else _) = 2
    rw [ite_eq_left rfl]
  refine ⟨⟨⟨root s,rfl,Object.own_put _ _ _⟩,?_,?_,rfl,rfl⟩,?_,rfl⟩
  · rw [pos]
    exact ⟨ctor,rfl,Object.own_put _ _ _⟩
  · rw [pos]
    exact ⟨target s,rfl⟩
  · rw [pos]
    exact ⟨target s,rfl,Object.own_put _ _ _⟩

end Example

theorem realized {p : Program} {strict : Bool} (ok : Verified strict p) :
    ∃ r, ∃ w : World Unit, Live r p.site w ∧ Executed strict p r w :=
  ⟨_,_,Example.live _,ok.2.2 _ _ _ (Example.live _)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalBrand

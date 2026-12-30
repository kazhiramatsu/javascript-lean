import Test262TemporalEraValidationWalk

/-!
Build both source lists before evaluating either loop and transport the second
array through every throw, caught error and successful construction in the first.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEraValidation
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil EraValidation
open TemporalTypes (TypeErrorInfo Fault)
open TemporalInvalid (Realm Site)
open GeneratorMeta (ascii key str)
open TemporalLunarDelta (numeric present allRead)
open Objects.Intl hiding Request
open TemporalTypes (Global Caught)
open TemporalMonthBound (LiteralObject literal)
open TemporalMonthCap (Allocated Dense allocate)
open TemporalLunarDelta (Preserves)

variable {g : Scenario} {a : Row} {p : Program} {f : Fault}
variable {q : Request} {v : Payload} {yes : Bool}
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i j n : Nat}
variable {rs : List Row} {h h' : Heap S} {vs : List Objects.Value} {value : Objects.Value}

def Other (strict : Bool) (r : Realm) (e : TypeErrorInfo) (g : Scenario) (w : World S)
    (rs : List Row) (second : Option ObjectId) (t : World S) :=
  match second with
  | none => rs = [] ∧ t = w
  | some j => Visits strict r e g false j w 0 rs (names rs) t

theorem later {z : World S} {second : Option ObjectId}
    (strict : Bool) (live : Live r e g w) (table : Additional r z rs u second)
    (ex : u.extendsHeap w) (ordinary : rs ≠ [] → g.style ≠ .mixed)
    (ok : rs.all (checkRow g false)) :
    ∃ t, Other strict r e g w rs second t ∧ w.extendsHeap t := by
  cases table with
  | none empty => exact ⟨w,⟨empty,rfl⟩,World.unchanged w⟩
  | some nonEmpty made =>
    exact visit strict live (plain (ordinary nonEmpty) r w.heap rs)
      (made.dense.keep (fun _ _ n => (ex.2 _ _ n).1)) ok

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (w t : World S) :=
  ∃ z vs j u second v, Source r p.scenario p.supported w z vs j ∧
    Additional r z p.other u second ∧
    Visits strict r e p.scenario true j u 0 p.supported vs v ∧
    Other strict r e p.scenario v p.other second t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  p.supported.isEmpty = false ∧ ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (w : World S),
    Live r e p.scenario w → ∃ t, Executed strict r e p w t

theorem verified (ok : check p) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨nonEmpty,bound1,bound2,ordinary⟩ := shapeFacts ok.1.1
  refine ⟨nonEmpty,?_⟩
  intro S r e w live
  obtain ⟨z,vs,j,first⟩ := source r w bound1 ok.1.2
  obtain ⟨u,second,table,ex⟩ := additional r z bound2
  have keep : Preserves z.heap u.heap := fun _ _ h => (ex.2 _ _ h).1
  have a := World.append first.kept ex
  obtain ⟨v,one,step⟩ := visit strict (live.keep a) (first.loaded.keep keep)
    (first.stream.keep keep) ok.1.2
  have b := World.append a step
  obtain ⟨t,two,final⟩ := later strict (live.keep b) table step ordinary ok.2
  exact ⟨t,z,vs,j,u,second,v,first,table,one,two,World.append b final⟩

theorem realized {strict : Bool} (ok : Verified strict p) :
    ∃ r e, ∃ w t : World Unit, Live r e p.scenario w ∧ Executed strict r e p w t := by
  obtain ⟨r,e,w,live⟩ := possible p.scenario
  obtain ⟨t,h⟩ := ok.2 _ _ _ _ live
  exact ⟨r,e,w,t,live,h⟩

end JsProof.Test262.TemporalEraValidation

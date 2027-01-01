import FlowTemporalMonthHidden

/-!
Calendar days-in-month scripts. File equivalence is existential in
the output, including every fresh global and every compatible realm.
The VM fixes one full output regardless of the supplied hooks. The
older profile leaves the symbol counter unobserved at the final pull,
as witnessed by hidden_output.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalMonth
open GeneratorMeta (V key str ascii)
open ArrayCallback (indexValue)
open TopLevel (Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : TemporalMonth.Realm} {p : TemporalMonth.Program}
  {strict era : Bool} {sys : Machine S} {row : Row} {i j k n m y a b tab : Nat}
  {ref : Option ObjectId} {e f d : Env} {o : Object} {x v : V}
variable {call : Calls S} {global : Object}
open Assign (indexKey)
variable {right left : V}
variable {tables : Tables}
open Iteration (Indexed.Cursor)
open Objects.Iteration Objects.Assignment


structure File (strict : Bool) (p : TemporalMonth.Program) : Prop where
  listed : p.target.Listed
  getter : "daysInMonth" ∈ TemporalAPI.getters p.kind.family.name
  bounds : Bounds p
  left : All p p.a
  right : All p p.b
  run : ∀ {S : Type} (r : TemporalMonth.Realm) (w : World S) (o : Object),
    Live r p w → New o → ∃ f t, Eval strict p r w o f t

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · intro ok
    refine ⟨ok.listed,ok.getter,ok.bounds,ok.left,ok.right,?_⟩
    intro S r w o live fresh
    obtain ⟨f,t,run⟩ := ok.run r w o live fresh
    let invoke : Calls S := fun _ _ _ h => (.normal .undef,h)
    exact projection (canonical_result live fresh ok.bounds ok.left ok.right
      (run false invoke ⟨invoke,fun _ _ => false⟩)).2
  intro ok
  refine ⟨ok.listed,ok.getter,ok.bounds,ok.left,ok.right,?_⟩
  intro S r w o live fresh
  obtain ⟨f,t,run,_⟩ := canonical strict live fresh ok.bounds ok.left ok.right
  exact ⟨f,t,run⟩

theorem realized (h : File strict p) :
    ∃ f t, Eval strict p Example.realm (Example.world p) {} f t ∧
      Post strict p Example.realm (Example.world p) {} f t :=
  canonical strict (Example.live p) ⟨rfl,rfl,rfl,rfl⟩ h.bounds h.left h.right

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalMonth.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Tokens}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TemporalMonth.pass raw comment tokens parsed ok strict)

end JsProof.Test262.TemporalMonthComposition

import FlowTemporalDeltaPair

/-!
Both operand identities are fresh even when the two constructor inputs
produce equal values. The plan reads the actual constructor and mode
spellings. Checked input links them to the witnesses of the old file
predicate, without supplying any callback postcondition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDeltaComposition
open Objects Objects.Temporal TemporalWorld TemporalDelta
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live Ready)
open TemporalRound (Point Held Created Args)
open TemporalConstruct (Literal)
open Values (Text)
open Rounding (Mode)
open Flow (Runs)
variable {S : Type} {w u v t z : World S} {r : TemporalInvalid.Realm}
  {strict since hours : Bool} {p : TemporalDelta.Program}
  {sys : Machine S} {i j k : ObjectId} {a b : Point}
  {m : Mode} {x : Text} {xs ys : List Literal} {d : Duration} {row : Row}

open TemporalOptions (Clean)
open TemporalInvalidComposition (test_step)

def atPoints (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalDelta.Program)
    (a b : Point) (m : Mode) : Code S Unit :=
  (spawn r a).bind fun i => (spawn r b).bind fun j =>
    seq (ensure (decide (i ≠ j))) (runTable strict r p a b m i j)

theorem points_iff :
    Runs sys (atPoints strict r p a b m) w () z ↔ Executed strict r p a b m w z := by
  rw [atPoints,Runs.bind_iff]
  constructor
  · rintro ⟨i,t,x,rest⟩
    obtain ⟨j,u,y,steps⟩ := Runs.bind_iff.mp rest
    obtain ⟨ne,done⟩ := test_step.mp steps
    have first := spawn_iff.mp x
    have second := spawn_iff.mp y
    have run := table_iff.mp done
    exact ⟨i,j,t,u,first,second,of_decide_eq_true ne,run,
      World.append (after_create first).1 (World.append (after_create second).1
        (table_extends run))⟩
  · rintro ⟨i,j,t,u,first,second,ne,done,_⟩
    exact ⟨i,t,spawn_iff.mpr first,Runs.bind_iff.mpr
      ⟨j,u,spawn_iff.mpr second,test_step.mpr ⟨decide_eq_true ne,table_iff.mpr done⟩⟩⟩

def compile (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalDelta.Program) :
    Code S Unit :=
  match TemporalRound.convert p.first, TemporalRound.convert p.second,
      Rounding.readMode p.spelling with
  | some a, some b, some m => atPoints strict r p a b m
  | _,_,_ => .blocked "unsupported Temporal operand or rounding mode"

def Executes (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalDelta.Program)
    (w z : World S) := Trace (compile strict r p) w () z

theorem execution_iff (ok : Checked p a b m) :
    Executes strict r p w z ↔ Executed strict r p a b m w z := by
  rw [Executes,trace_iff,compile,ok.first.conversion,ok.second.conversion,ok.mode]
  exact points_iff

theorem unique (left : Executes strict r p w t) (right : Executes strict r p w u) :
    t = u := (TemporalWorld.unique left right).2

theorem appended {A : Type} {next : Code S A} {answer : A} (first : Executes strict r p w t) :
    Trace (seq (compile strict r p) next) w answer u ↔ Trace next t answer u := by
  rw [trace_iff,seq_iff,trace_iff]
  constructor
  · rintro ⟨_,start,tail⟩
    cases unique first (trace_iff.mpr start)
    exact tail
  · exact fun tail => ⟨_,trace_iff.mp first,tail⟩

def File (strict : Bool) (p : TemporalDelta.Program) :=
  ∃ a b m, Checked p a b m ∧ ∀ (S : Type) (r : TemporalInvalid.Realm) (w : World S),
    Live r p.site w → Clean r w → ∃ z, Executes strict r p w z

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨a,b,m,ok,all⟩
    exact ⟨a,b,m,ok,fun S r w live clean =>
      (exists_congr fun _ => execution_iff ok).mp (all S r w live clean)⟩
  · rintro ⟨a,b,m,ok,all⟩
    exact ⟨a,b,m,ok,fun S r w live clean =>
      (exists_congr fun _ => execution_iff ok).mpr (all S r w live clean)⟩

theorem realized (ok : File strict p) :
    ∃ r, ∃ w z : World Unit, Live r p.site w ∧ Clean r w ∧
      Executes strict r p w z ∧ w.extendsHeap z := by
  obtain ⟨_,_,_,checked,all⟩ := ok
  have live := TemporalInvalid.Example.live p.site
  have clean : Clean TemporalInvalid.Example.realm (TemporalInvalid.Example.world p.site) :=
    ⟨{},rfl,rfl,fun _ => rfl⟩
  obtain ⟨z,run⟩ := all _ _ _ live clean
  obtain ⟨_,_,_,_,_,_,_,_,later⟩ := (execution_iff checked).mp run
  exact ⟨_,_,z,live,clean,run,later⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalDelta.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right' (and_congr_right' file_iff)

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,file_iff.mpr (verified ok strict)⟩

end JsProof.Test262.TemporalDeltaComposition

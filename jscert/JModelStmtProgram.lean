import JModelStmtLast

/-!
Compile both statements after declaration instantiation. Pass the
completion and the resulting frame through any following list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.PairRun
open Test262 Test262.StatementPair
open GeneratorMeta (V num key str unpack repack)
open Flow (Runs)
open Flow.Linear (Code machine effect fetch fetching require require_iff)
variable {s t u w : StatementPair.Frame} {p : StatementPair.Program}
  {place : Place} {head : StatementPair.Head} {tail : StatementPair.Last}
  {slot value : Option V} {strict : Bool} {src input : String}

abbrev Statement := Sum StatementPair.Head StatementPair.Last

def single (place : Place) : Statement → Code StatementPair.Frame (Option V)
  | .inl a => first a
  | .inr z => last place z

def body (p : StatementPair.Program) : List Statement := [.inl p.first,.inr p.last]

def program (place : Place) (p : StatementPair.Program) : Code StatementPair.Frame (Option V) :=
  (reserve place p).bind fun _ => StatementList.compile (single place) (body p) place.seed

theorem ran_iff :
    Runs machine (program place p) s slot t ↔ StatementPair.Ran place p s slot t := by
  rw [program,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,e,enter,rest⟩
    obtain ⟨x,u,one,rest⟩ := StatementList.cons.mp rest
    obtain ⟨y,w,two,done⟩ := StatementList.cons.mp rest
    obtain ⟨fst,rfl⟩ := first_iff.mp one
    obtain ⟨rfl,rfl⟩ := StatementList.nil.mp done
    exact ⟨e,u,y,reserve_iff.mp enter,fst,last_iff.mp two,rfl⟩
  · rintro ⟨e,u,y,enter,one,two,rfl⟩
    exact ⟨(),e,reserve_iff.mpr enter,StatementList.cons.mpr
      ⟨p.first.slot,u,first_iff.mpr ⟨one,rfl⟩,StatementList.cons.mpr
        ⟨y,t,last_iff.mpr two,.done⟩⟩⟩

theorem appended {rest : List Statement} :
    Runs machine ((reserve place p).bind fun _ =>
      StatementList.compile (single place) (body p ++ rest) place.seed) s slot t ↔
    ∃ prior mid, StatementPair.Ran place p s prior mid ∧
      Runs machine (StatementList.compile (single place) rest prior) mid slot t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,e,enter,run⟩
    obtain ⟨prior,mid,pair,tail⟩ := StatementList.append.mp run
    exact ⟨prior,mid,ran_iff.mp (Runs.bind_iff.mpr ⟨(),e,enter,pair⟩),tail⟩
  · rintro ⟨prior,mid,pair,tail⟩
    obtain ⟨⟨⟩,e,enter,head⟩ := Runs.bind_iff.mp (ran_iff.mpr pair)
    exact ⟨(),e,enter,StatementList.append.mpr ⟨prior,mid,head,tail⟩⟩

theorem trace_iff : Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program place p) s)
      (Flow.VM.start (.done slot) t) ↔
    StatementPair.Ran place p s slot t := Flow.VM.execution_iff.trans ran_iff

end JsProof.JSCert.Registered.PairRun

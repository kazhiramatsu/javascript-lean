import FlowAggregateIterCounter
import FlowAggregateIterFailure
import FlowAggregateIterOrder

/-!
A source fixes the harness, the tested iteration and the assertions.
For a counter the proof constructs a sufficient budget from its length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AggregateIterComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Values (Text)
open ErrorTextComposition (Operation)
open Objects.Assignment.Closing (Hooks)
open Objects.Keyed.Constructor (Reason)
open AggregateIter (V Receipt)
open AggregateIter (Mode Memory Scenario initial firstId arrayRoot ctor ops dispatch
  hooks root symbol Store Actions Check Failure Reading)
open GlobalVisibility (varKey)
open ErrorSequenceComposition (invoke invoke_eq)
variable {h t : Store} {i j n fuel : Nat} {v : V} {c : Objects.Completion V}
  {act : Actions} {sc : Scenario} {f : Failure} {e : Bool} {xs ys : List Check}

open AggregateIter (lex parse approved)

variable {p : AggregateIter.Program} {mode : Mode}

def ReadingObserved (r : Reading) :=
  r.n ≤ Objects.Arrays.maxLength ∧
  ∃ t, Trace (run (.counter (r.n+1)) (r.n+1)) (initial (.counter (r.n+1)))
    (.normal (.object firstId)) t ∧ t.extra.count = r.count ∧ t.extra.values = r.values

theorem reading_iff (r : Reading) : ReadingObserved r ↔ r.Observed := by
  constructor
  · rintro ⟨bound,t,path,count,entries⟩
    exact ⟨bound,t,((budget_iff bound).mp path).2.2,count,entries⟩
  · rintro ⟨bound,t,ran,count,entries⟩
    exact ⟨bound,t,(budget_iff bound).mpr ⟨Nat.lt_succ_self _,rfl,ran⟩,count,entries⟩

def Observed (mode : Mode) (p : AggregateIter.Program) :=
  p.mode = mode ∧
  match p with
  | .failures xs => Series xs 1
  | .array r => ReadingObserved r
  | .order act n => Ordered act n

theorem observed_iff : Observed mode p ↔ AggregateIter.Observed mode p := by
  unfold Observed AggregateIter.Observed
  refine and_congr Iff.rfl ?_
  cases p with
  | failures => exact series_iff
  | array r => exact reading_iff r
  | order => exact order_iff

theorem approved_iff : approved mode p = true ↔ Observed mode p :=
  AggregateIter.approved_iff.trans observed_iff.symm

def Pass (mode : Mode) (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed mode p

theorem pass_iff {strict src} : Pass mode strict src ↔ AggregateIter.Pass mode strict src := by
  constructor
  · rintro ⟨_,_,input,parsed,path⟩; exact ⟨_,_,input,parsed,observed_iff.mp path⟩
  · rintro ⟨_,_,input,parsed,ran⟩; exact ⟨_,_,input,parsed,observed_iff.mpr ran⟩

theorem verified {raw header body : String} {ts p mode}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved mode p = true) (strict : Bool) : Pass mode strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {strict src} (ok : Pass mode strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved mode p = true :=
  AggregateIter.Pass.replay (pass_iff.mp ok)

end JsProof.Test262.AggregateIterComposition

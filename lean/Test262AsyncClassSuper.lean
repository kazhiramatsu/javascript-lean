import Test262AsyncClassSuperRun
import Test262AsyncClassSuperRead
import Test262AsyncClassSuperLookup

/-!
The Script without $DONE checks a native promise synchronously. The other Scripts must observe their assertions and a single successful report, with no pending rejection. The bound is exact for arbitrary returned and expected UTF-16 texts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncClassSuper
open JsProof.Values (Text)

def one := empty.alloc.notify 0 [] success

def Immediate :=
  empty.alloc.settle 0 success = some one ∧
  one.lookup 0 = some (.settled success) ∧
  one.queue = [] ∧ one.unhandled = [] ∧
  native.instanceTest (.object 14) 8 = some true

theorem immediate : Immediate := ⟨rfl,rfl,rfl,rfl,rfl⟩

def approved (jobs : Bool) : Program → Bool
  | .bare => !jobs
  | .inherited p x y => jobs && (driver p x y).check 2

theorem checked_iff {jobs p x y} :
    approved jobs (.inherited p x y) = true ↔ jobs = true ∧ x = y := by
  change (jobs && (driver p x y).check 2) = true ↔ _
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,passes_iff.mp (AsyncEdge.Driver.checked b)⟩
  · rintro ⟨a,rfl⟩
    refine ⟨a,?_⟩
    have r := ready p x
    unfold AsyncEdge.Driver.check
    rw [(r.replay 2).mpr (Nat.le_refl _),Option.any_some]
    exact decide_eq_true r.accepted

def Settled (p : Phase) (x : Text) :=
  awaited p [] = some operand ∧
  (start p x).tasks.lookup 0 = some (.pending [.report]) ∧
  (start p x).tasks.lookup 1 = some (.settled (fulfilled x)) ∧
  (start p x).tasks.lookup 2 = some (.pending []) ∧
  (start p x).tasks.queue = [(.compare,fulfilled x)] ∧
  AsyncEdge.Execution (driver p x x) (start p x) (history p x x) (finished p x x) ∧
  history p x x = [(.compare,fulfilled x),(.report,success)] ∧
  (finished p x x).tasks.lookup 0 = some (.settled success) ∧
  (finished p x x).tasks.lookup 1 = some (.settled (fulfilled x)) ∧
  (finished p x x).tasks.lookup 2 = some (.settled success) ∧
  (finished p x x).tasks.queue = [] ∧ (finished p x x).tasks.unhandled = [] ∧
  (finished p x x).data.assertions = [(string x,string x)] ∧
  (finished p x x).data.reports = [[undef]] ∧
  (finished p x x).data.localX = (match p with | .body => string x | .parameter => operand) ∧
  ∀ n, (∃ t, (driver p x x).run n = some t) ↔ 2 ≤ n

theorem settled (p : Phase) (x : Text) : Settled p x := by
  obtain ⟨a,b,c,d,_⟩ := first_job p x
  obtain ⟨_,f,g,h,i,j,_⟩ := completed p x x
  obtain ⟨e,k,_⟩ := post p x
  refine ⟨?_,b,a,c,d,ready p x,?_,e,f,g,h,i,j,k,?_,exact_budget p x x⟩
  · cases p <;> rfl
  · unfold history
    rw [correct]
  · cases p <;> rfl

def Effects (jobs strict : Bool) : Program → Prop
  | .bare => jobs = false ∧ Direct strict ∧ Immediate
  | .inherited p x y =>
    jobs = true ∧ x = y ∧ Linked strict ∧ Selected ∧ Settled p x

def Observed (jobs strict : Bool) (p : Program) :=
  approved jobs p = true ∧ Effects jobs strict p

theorem evaluated {p jobs} (strict : Bool) (ok : approved jobs p = true) :
    Observed jobs strict p := by
  refine ⟨ok,?_⟩
  cases p with
  | bare =>
    cases jobs with
    | false => exact ⟨rfl,direct_done strict,immediate⟩
    | true => cases ok
  | inherited phase x y =>
    obtain ⟨a,b⟩ := checked_iff.mp ok
    exact ⟨a,b,linked strict,selected,settled phase x⟩

def Pass (jobs strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed jobs strict p

theorem verified {raw header body : String} {ts p jobs}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved jobs p = true) (strict : Bool) :
    Pass jobs strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass jobs strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    Runtime.Lex.Scanned false false (bytes b) ts ∧ parse ts = some p ∧ approved jobs p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,AsyncFromSync.scanned scan,parsed,run.1⟩

end JsProof.Test262.AsyncClassSuper

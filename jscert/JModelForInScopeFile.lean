import JModelForInScopeMembers

/-!
Recover captures and binding lookup from a single-key head, or create
separate closure cells for the two-key and three-key programs. The digit
case is a for-of Script despite its directory. It consumes three values
and checks a fourth done result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInScopeFile
open Test262 Test262.ForInScope
open ForOf.Lexical (Memory Answer num)
open IsolatedRead
open AsyncMachine (Ends)
open Values (Text)

abbrev Digits := Memory × Text

def pulls (a : Objects.Object) (i : Nat) : Nat → Digits → Job Digits
  | 0,s => (demand (ForOf.Sparse.step .direct a i)).bind fun
    | (.done,_) => .done s
    | _ => .blocked "expected iterator completion"
  | n+1,s => (demand (ForOf.Sparse.step .direct a i)).bind fun
    | (.value x,_) =>
      (demand (appendDigit s.1 s.2 x)).bind fun t => pulls a (i+1) n t
    | _ => .blocked "missing digit"

def entries : Job Digits :=
  (demand (Objects.Arrays.literal (some 1) values)).bind fun a =>
    pulls a 0 3 (⟨.tdz,[]⟩,[])

set_option maxRecDepth 18000 in
set_option exponentiation.threshold 4096 in
theorem digits_eq : extract entries = stringLoop := by
  rw [retained_digits]; rfl

def trial : ForInScope.Action → Job (List Answer)
  | .members => ForInScopeMembers.inspect
  | .digits => entries.bind fun pair => .done [.normal (text pair.2)]
  | .tdz _ v => ForInScopeCells.TDZ v

theorem trial_eq (a : ForInScope.Action) : extract (trial a) = observe a := by
  cases a with
  | members => exact ForInScopeMembers.members_eq
  | digits =>
    rw [trial,link,digits_eq,observe,digits]
    rfl
  | tdz imm v => exact ForInScopeCells.tdz_eq imm v

def Evidence : ForInScope.Program → Prop
  | .probe f qs => ∃ s, Ends (ForInScopeCells.probe f) () s () ∧
      ∀ q ∈ qs, Ends (demand (s.call q.site)) () q.expected ()
  | .boundary x => Ends (ForInScopeCells.pair x) () ⟨true,true,true,2,3⟩ ()
  | .trial a expected => Ends (trial a) () expected ()

theorem observed {p : ForInScope.Program} : Evidence p ↔ Observed p := by
  constructor
  · cases p with
    | probe f qs =>
      rintro ⟨s,ran,tests⟩
      rw [trace,ForInScopeCells.probe_eq] at ran
      refine .probe ran ?_
      intro q member
      have ok := tests q member
      rw [trace,asked] at ok
      exact ok
    | boundary => rw [Evidence,trace,ForInScopeCells.pair_eq]; exact Observed.boundary
    | trial => rw [Evidence,trace,trial_eq]; exact Observed.trial
  · intro ok
    cases ok with
    | probe ran tests =>
      refine ⟨_,trace.mpr (by rw [ForInScopeCells.probe_eq]; exact ran),?_⟩
      intro q member
      rw [trace,asked]
      exact tests q member
    | boundary ok => rw [Evidence,trace,ForInScopeCells.pair_eq]; exact ok
    | trial ok => rw [Evidence,trace,trial_eq]; exact ok

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {mode : ForInScope.Mode} {strict : Bool} {src : String} :
    ForInScope.Pass mode strict src ↔
      allowed mode strict = true ∧
      Accepted sys s ForInScope.lex (ForInScope.read mode) strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨k,ts,p,h,r,d⟩ => ⟨k,ts,p,h,r,observed.mpr d⟩,
    fun ⟨k,ts,p,h,r,d⟩ => ⟨k,ts,p,h,r,observed.mp d⟩⟩

end JsProof.JSCert.Registered.ForInScopeFile

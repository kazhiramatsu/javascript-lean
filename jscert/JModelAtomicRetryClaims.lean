import JModelAtomicRetryPool

/-!
Gap checks consume one count. Loop checks assign through every zero
and the first nonzero reply, then consume exactly one report. Terminal
acceptance requires that neither input list has a leftover element.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicRetryClaims
open Test262 Test262.AtomicRetry
open Flow.Linear (Code machine fetch insist)
open AsyncWaitInput (fetch_iff guard_iff)
abbrev Feed := List Nat × List Values.Text
variable {xs : List Nat} {rs : List Values.Text} {cs : List Claim}
    {u : Feed} {n : Nat} {a : Notice} {text : Values.Text}

def step (c : Claim) : Code Feed Unit :=
  .read fun input =>
    match c,input with
    | .gap _ expected,(n::ns,replies) =>
      insist (decide (n = expected)) (.write (ns,replies) (.done ()))
    | .loop _ expected msg,(ns,got::rest) =>
      fetch (poll ns) fun (value,tail) =>
        insist (decide (value = expected)) <| insist (decide (got = msg)) <|
          .write (tail,rest) (.done ())
    | _,_ => .blocked "missing notify result or mailbox report"

theorem gap {value : Nat} : Flow.Runs machine (step (.gap a n)) (value::xs,rs) () u ↔
    value = n ∧ (xs,rs) = u := by
  rw [step,Flow.Runs.read_iff,guard_iff,decide_eq_true_eq,Flow.Runs.write_iff,
    Flow.Runs.done_iff,and_iff_right rfl]

theorem loop {got : Values.Text} :
    Flow.Runs machine (step (.loop a n text)) (xs,got::rs) () u ↔
      ∃ tail, Assigned xs n tail ∧ got = text ∧ (tail,rs) = u := by
  rw [step,Flow.Runs.read_iff,fetch_iff]
  constructor
  · rintro ⟨⟨v,tail⟩,polled,last⟩
    obtain ⟨hit,more⟩ := guard_iff.mp last
    obtain ⟨msg,done⟩ := guard_iff.mp more
    cases of_decide_eq_true hit
    exact ⟨tail,assigned_iff.mp polled,of_decide_eq_true msg,
      (Flow.Runs.done_iff.mp (Flow.Runs.write_iff.mp done)).2⟩
  · rintro ⟨tail,ok,rfl,rfl⟩
    exact ⟨_,assigned_iff.mpr ok,guard_iff.mpr ⟨decide_eq_true rfl,
      guard_iff.mpr ⟨decide_eq_true rfl,.write .done⟩⟩⟩

def Checked (cs : List Claim) (ns : List Nat) (reports : List Values.Text) :=
  Flow.Runs machine (Flow.Series.compile step cs) (ns,reports) () ([],[])

theorem loop_iff {got : Values.Text} :
    Checked (.loop a n text::cs) xs (got::rs) ↔
      ∃ tail, poll xs = some (n,tail) ∧ got = text ∧ Checked cs tail rs := by
  rw [Checked,Flow.Series.cons]
  constructor
  · rintro ⟨mid,one,more⟩
    obtain ⟨tail,hit,msg,rfl⟩ := loop.mp one
    exact ⟨tail,assigned_iff.mpr hit,msg,more⟩
  · rintro ⟨tail,hit,msg,more⟩
    exact ⟨_,loop.mpr ⟨tail,assigned_iff.mp hit,msg,rfl⟩,more⟩

end JsProof.JSCert.Registered.AtomicRetryClaims

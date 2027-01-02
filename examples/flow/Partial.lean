import FlowInput

/-! Two different non-returning paths. The same contract holds for every
BigInt on each export. A returned answer certifies a nonzero initial
argument, the exact quotient, and preservation of the caller's heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace UserProof
open JsProof.Flow FlowInput Conditions

def quotient := bigint "quotient" (fun x => x ≠ 0) (fun x => (120 : Int).tdiv x)

def spec (name : String) : Contract where
  name := name
  pre _ _ args := ∃ x, args = [big x]
  post h _ args out t := t = h ∧ ∀ x, args = [big x] →
    x ≠ 0 ∧ out = .ok (big ((120 : Int).tdiv x))

def contracts := [quotient,spec "retry",spec "wait"]

def divFn : Decl := ⟨"quotient",["x"],false,
  [.ret (.binary .div (.lit (big 120)) (.ident "x"))]⟩

def test := Expr.binary .eq (.ident "x") (.lit (big 0))
def retry : Decl := ⟨"retry",["x"],true,[
  .branch test (.block [.ret (.call (.ident "retry") [.ident "x"])]) .skip,
  .ret (.call (.ident "quotient") [.ident "x"])]⟩
def waitFn : Decl := ⟨"wait",["x"],true,[
  .branch test (.block [.loop (.lit (flag true)) (.block [])]) .skip,
  .ret (.call (.ident "retry") [.ident "x"])]⟩

def loopInvariant : Partial.Invariant :=
  ⟨fun q _ => q = VM.forever,fun _ _ _ _ => False⟩

abbrev pureSteps := Partial.silent (expand program)
def entryState (h : Heap) (r : Val) (x : Int) : World :=
  ⟨h,[Env.params ["x"] [big x]],r⟩

theorem live (name : String) : (spec name).live program :=
  Contract.witness (args := [big 0]) (fun _ mem => by cases List.mem_singleton.mp mem; trivial)
    ⟨0,rfl⟩

theorem divide : Partial.Body program contracts loopInvariant divFn quotient := by
  rintro h r args ⟨x,rfl,nz⟩
  let s := entryState h r x
  have ran : Runs pureSteps (code program divFn) s (.ok (big ((120 : Int).tdiv x))) s :=
    Runs.returned (Runs.binary (x := big 120) (y := big x) (u := s)
      .done rfl (.localValue rfl) (div_big _ _ nz))
  apply (Partial.Local.silent_iff ran).mpr
  refine ⟨rfl,?_⟩
  intro y eq _
  cases (List.cons.inj eq).1
  rfl

theorem guardFalse {x : Int} (nz : x ≠ 0) (h : Heap) (r : Val) :
    Runs pureSteps (eval program test) (entryState h r x) (.ok (flag false)) (entryState h r x) := by
  refine Runs.binary (x := big x) (y := big 0) (u := entryState h r x)
    (.localValue rfl) rfl .done ?_
  change some (Except.ok (ε := Abrupt) (flag (decide (x = 0)))) = _
  rw [decide_eq_false nz]

theorem retryBody : Partial.Body program contracts loopInvariant retry (spec "retry") := by
  rintro h r args ⟨x,rfl⟩
  by_cases zero : x = 0
  · subst x
    repeat first | apply Partial.Local.read.mpr | apply Partial.Local.write.mpr
    refine Partial.Local.next (Partial.call (id := 2) (fn := retry) (c := spec "retry")
      (post := (spec "retry").ensures _ .undef [big 0]) rfl rfl rfl ⟨0,rfl⟩ (fun _ _ yes => yes)) ?_
    exact fun _ _ yes => False.elim ((yes.1.2 0 rfl).1 rfl)
  · apply Partial.Local.statement (Runs.branch (guardFalse zero h r) .done)
    repeat apply Partial.Local.read.mpr
    refine Partial.Local.next (Partial.call (id := 1) (fn := divFn) (c := quotient)
      (post := quotient.ensures _ .undef [big x]) rfl rfl rfl ⟨x,rfl,zero⟩ (fun _ _ yes => yes)) ?_
    rintro out t ⟨post,_,_⟩
    have result := post.2 x rfl zero
    subst out
    refine ⟨post.1,?_⟩
    intro y same
    cases (List.cons.inj same).1
    exact ⟨zero,rfl⟩

theorem waitBody : Partial.Body program contracts loopInvariant waitFn (spec "wait") := by
  rintro h r args ⟨x,rfl⟩
  by_cases zero : x = 0
  · subst x
    repeat first | apply Partial.Local.read.mpr | apply Partial.Local.write.mpr
    exact ⟨trivial,rfl,fun _ _ no => False.elim no⟩
  · apply Partial.Local.statement (Runs.branch (guardFalse zero h r) .done)
    repeat apply Partial.Local.read.mpr
    refine Partial.Local.next (Partial.call (id := 2) (fn := retry) (c := spec "retry")
      (post := (spec "retry").ensures _ .undef [big x]) rfl rfl rfl ⟨x,rfl⟩ (fun _ _ yes => yes)) ?_
    rintro out t ⟨post,_,_⟩
    have result := (post.2 x rfl).2
    subst out
    exact post

theorem checked : Partial.Checked program contracts := by
  have rows : Partial.Rows program contracts loopInvariant program contracts :=
    .cons rfl (bigint_live (z := 1) (by decide)) divide
      (.cons rfl (live "retry") retryBody (.cons rfl (live "wait") waitBody .nil))
  apply rows.withInvariant (by intro eq; cases eq) (by decide +kernel)
  intro q s eq
  change q = VM.forever at eq
  subst q
  repeat first | apply Partial.Local.read.mpr | apply Partial.Local.write.mpr
  exact ⟨trivial,rfl,fun _ _ no => False.elim no⟩

/-- At zero the strong postcondition rules out any return. Prefix safety
then supplies a productive divergence witness for each export. -/
theorem zero_spins {id fn name} (found : Module.functionAt program id = some fn)
    (listed : contractAt contracts id = some (spec name)) (s : World) (r : Val) :
    VM.Spins (expand program) (VM.start (entryCall id r [big 0]) s) := by
  have safe := checked.invoke (s := s) (r := r) (args := [big 0]) found listed ⟨0,rfl⟩
  apply safe.spins_iff.mpr
  rintro ⟨_,_,_,post,_,_⟩
  exact (post.2 0 rfl).1 rfl

def answer (s : World) (x : Int) : Post World Reply :=
  fun out t => out = .ok (big ((120 : Int).tdiv x)) ∧ t = s

/-- The positive termination claim is independent of the partial proof. -/
theorem retry_nonzero (s : World) (r : Val) {x : Int} (nz : x ≠ 0) :
    wp (system program) (entryCall 2 r [big x]) (answer s x) s := by
  refine wp.send_iff.mpr ⟨trivial,?_⟩
  apply wp.enter.mpr
  apply wp.statement (Runs.branch (guardFalse nz s.heap r).erase .done)
  repeat apply wp.read.mpr
  let u := entryState s.heap .undef x
  have run : Runs (system program) (code program divFn) u (.ok (big ((120 : Int).tdiv x))) u :=
    Runs.returned (Runs.binary (x := big 120) (y := big x) (u := u)
      .done rfl (.localValue rfl) (div_big _ _ nz))
  let v := entryState s.heap r x
  have div : wp (system program) (entryCall 1 .undef [big x]) (answer v x) v := by
    refine wp.send_iff.mpr ⟨trivial,?_⟩
    apply wp.enter.mpr
    exact ⟨_,_,run,rfl,rfl⟩
  refine wp.next div ?_
  rintro _ _ ⟨rfl,rfl⟩
  exact wp.done.mpr ⟨rfl,rfl⟩

theorem wait_nonzero (s : World) (r : Val) {x : Int} (nz : x ≠ 0) :
    wp (system program) (entryCall 3 r [big x]) (answer s x) s := by
  refine wp.send_iff.mpr ⟨trivial,?_⟩
  apply wp.enter.mpr
  apply wp.statement (Runs.branch (guardFalse nz s.heap r).erase .done)
  repeat apply wp.read.mpr
  refine wp.next (retry_nonzero _ _ nz) ?_
  rintro _ _ ⟨rfl,rfl⟩
  exact wp.done.mpr ⟨rfl,rfl⟩

def entry := 3
def issue := Issue.divergence

theorem counterexample : Counterexample program contracts entry issue := by
  refine ⟨rfl,by decide +kernel,?_,waitFn,spec "wait",(Module.initial program).heap,
    .undef,[big 0],rfl,rfl,rfl,rfl,
    ⟨.inl rfl,trivial,fun _ mem => by cases List.mem_singleton.mp mem; trivial⟩,⟨0,rfl⟩,
    zero_spins (id := 3) (fn := waitFn) (name := "wait") rfl rfl _ _⟩
  intro c mem
  cases mem with
  | head => exact bigint_live (z := 1) (by decide)
  | tail _ more =>
    cases more with
    | head => exact live "retry"
    | tail _ last => cases List.mem_singleton.mp last; exact live "wait"

end UserProof

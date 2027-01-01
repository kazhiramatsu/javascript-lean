import FlowInstanceSpin

/-!
A source program with a genuine unbounded prototype walk. The receiver
is extensible, so its proxy may report itself as its own prototype.
No assumed behavior of a user function is needed for this example.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace JsProof.Flow.Instance.Example

abbrev State := VM.Config World Request Reply Reply

def advance (m : Module) : Nat → State → State
  | 0, c => c
  | n+1,c =>
    match VM.step (expand m) c with
    | .more next => advance m n next
    | _ => c

theorem trace (m : Module) (n : Nat) (c : State) :
    VM.Trace (expand m) c (advance m n c) := by
  induction n generalizing c with
  | zero => exact .refl
  | succ n ih =>
    rw [advance]
    cases edge : VM.step (expand m) c with
    | more d => exact .next edge (ih d)
    | _ => exact .refl

def code := "function cycle(){const p=new Proxy({},{getPrototypeOf(){return p}});return p instanceof cycle}"

def program := match parse code with
  | .ok m => m
  | .error _ => []

def start : State := VM.start (call program "cycle" []) (Module.initial program)

def atLoop (m : Module) : State → Prop
  | .active (.request (.instanceStep i p) _) s _ =>
    i ≠ p ∧ run (expand m) 200 (parent i) s = .done (.ok (.object i)) s
  | _ => False

theorem looping {m : Module} {c : State} (ok : atLoop m c) :
    VM.Spins (expand m) c := by
  cases c with
  | active code s k =>
    cases code with
    | request q f =>
      cases q with
      | instanceStep i p =>
        obtain ⟨ne,seen⟩ := ok
        have again : Runs (system m) (parent i) s (.ok (.object i)) s :=
          run_sound (m := system m) seen
        have edge : VM.Trace (expand m) (.active (.request (.instanceStep i p) f) s k)
            (.active (search i p) s (.push f k)) := .next rfl (walk_edge again ne _)
        apply VM.Spins.before _ edge
        refine spins (fun w a => w = s ∧ a = i) ⟨rfl,rfl⟩ ?_ _
        rintro _ _ ⟨rfl,rfl⟩
        exact ⟨_,_,again,ne,rfl,rfl⟩
      | _ => cases ok
    | _ => cases ok

theorem parsed : parse code = .ok program := by rfl

theorem reached : atLoop program (advance program 28 start) := by
  exact ⟨(by intro h; cases h),rfl⟩

theorem divergence : VM.Spins (expand program) start :=
  (looping reached).before (trace program 28 start)

theorem no_budget (n : Nat) : execute program n "cycle" [] = .exhausted :=
  divergence.exhausted n

end JsProof.Flow.Instance.Example

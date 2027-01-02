import JModelModuleTraversalTrace
import FlowModuleLiveFile
import Test262ModuleCache

/-!
Resume points, including those with no initializer, must name an actual
dependency. The namespace is initialized before reading its live export.
All cell writes use the existing environment machine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CacheBody
open Test262 Test262.ModuleCache
open ModuleLiveComposition (initializeSlot initialize_iff expression expression_iff)
open Flow.Linear (machine)
open Flow (Runs)
variable {p : ModuleCache.Program} {s t : ModuleLive.Env} {tr : ModuleTraversal.Trace}

def command (p : ModuleCache.Program) (event : String × Nat) : ModuleLiveComposition.Code Unit :=
  match p.children.lookup event.1 with
  | none => .blocked "unknown module in the trace"
  | some child =>
    match event.2,child.pause,child.value with
    | 0,_,_ => .done ()
    | 1,some _,some v => initializeSlot ⟨event.1,"x"⟩ (.scalar v)
    | 1,some _,none => .done ()
    | _,_,_ => .blocked "invalid segment"

theorem command_iff {x i} :
    Runs machine (command p (x,i)) s () t ↔ segment p s x i = some t := by
  rw [command,segment]
  dsimp only
  cases p.children.lookup x with
  | none => constructor <;> intro h <;> cases h
  | some child =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases i with
    | zero => simp [Runs.done_iff]
    | succ i =>
      cases i with
      | succ i => constructor <;> intro h <;> cases h
      | zero =>
        cases child.pause with
        | none => constructor <;> intro h <;> cases h
        | some v =>
          cases child.value with
          | none => simp [Runs.done_iff]
          | some => exact initialize_iff

def Played (p : ModuleCache.Program) (s : ModuleLive.Env) (tr : ModuleTraversal.Trace)
    (t : ModuleLive.Env) :=
  Runs machine (Flow.Series.compile (command p) tr) s () t

theorem played_iff : Played p s tr t ↔ Executes p s tr t := by
  induction tr generalizing s with
  | nil =>
    constructor
    · intro h; cases Flow.Series.empty.mp h; exact .done
    · intro h; cases h; exact .done
  | cons pair tail ih =>
    obtain ⟨x,i⟩ := pair
    rw [Played,Flow.Series.cons]
    constructor
    · rintro ⟨u,head,rest⟩
      exact .next (command_iff.mp head) (ih.mp rest)
    · intro h
      cases h with
      | next head rest => exact ⟨_,command_iff.mpr head,ih.mpr rest⟩

def readX (p : ModuleCache.Program) : ModuleLiveComposition.Code ModuleLiveComposition.Reply :=
  (initializeSlot ⟨p.name,"ns"⟩ (.space p.client.target)).bind fun _ =>
    expression p.db p.name (.property "ns" "x")

def Expected (p : ModuleCache.Program) (s : ModuleLive.Env) :=
  p.client.expected = none ∨
  ∃ d t, p.client.expected = some d ∧ Runs machine (readX p) s (.value (.scalar d)) t

theorem expected_iff : Expected p s ↔ Observes p s := by
  constructor
  · rintro (done | ⟨d,t,expected,h⟩)
    · exact .done done
    obtain ⟨_,u,init,read⟩ := Runs.bind_iff.mp h
    exact .read expected (initialize_iff.mp init) (expression_iff.mp read)
  · intro h
    cases h with
    | done no => exact .inl no
    | read d init read =>
      exact .inr ⟨_,_,d,Runs.bind_iff.mpr ⟨(),_,initialize_iff.mpr init,expression_iff.mpr read⟩⟩

end JsProof.JSCert.Registered.CacheBody

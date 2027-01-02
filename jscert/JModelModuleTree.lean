import JModelModuleStep
import JModelModuleRead
import Test262ModuleTreeRead
import Test262ModuleTreeDrive

/-!
Read the exact instruction list of each JavaScript file. Execution
distinguishes the root turn from a queue job. In the latter the driver
removes the selected head before delivering its reaction. Existence of
a finite successful drive is equivalent to the unbounded terminal
relation. No fixed budget is extracted from a relational derivation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleTurns
open Test262 Test262.ModuleTree
open Flow (Plan Runs System)
open ModuleStep (changeState Models)

variable {W Q R : Type} {sys : System (World × W) Q R}
  {s t : World} {w z : W} {ctx : Context}

def Loaded (sys : System (World × W) Q R) (w : W) (f : Modules.File) (src : Source) : Prop :=
  Modules.fileFormat f.name = some .javascript ∧ src.name = f.name ∧
  ModuleRead.Read sys (fun ts => Read.instructions ts.length ts) f (initial [],w)
    (src.requests,src.body) (initial [],w) ∧ Modules.admissible src.info = true

theorem loaded_iff {f : Modules.File} {src : Source} :
    Loaded sys w f src ↔ Parsed f src := by
  unfold Loaded
  rw [ModuleRead.read_iff]
  constructor
  · rintro ⟨format,name,⟨grammar,_⟩,valid⟩; exact ⟨format,name,grammar,valid⟩
  · intro p; exact ⟨p.format,p.identical,⟨p.grammar,rfl⟩,p.admissible⟩

def GraphRead (sys : System (World × W) Q R) (w : W) :
    List Modules.File → Graph → Prop
  | [],[] => True
  | f :: files,src :: graph => Loaded sys w f src ∧ GraphRead sys w files graph
  | _,_ => False

theorem graph_iff {files : List Modules.File} {graph : Graph} :
    GraphRead sys w files graph ↔ Reads files graph := by
  induction files generalizing graph with
  | nil =>
    cases graph with
    | nil => exact ⟨fun _ => .nil,fun _ => trivial⟩
    | cons => constructor <;> intro h <;> cases h
  | cons f fs ih =>
    cases graph with
    | nil => constructor <;> intro h <;> cases h
    | cons src rest =>
      constructor
      · rintro ⟨first,more⟩; exact .cons (loaded_iff.mp first) (ih.mp more)
      · intro h; cases h with
        | cons first more => exact ⟨loaded_iff.mpr first,ih.mpr more⟩

def turn (ctx : Context) : Turn → Plan (World × W) Q R Unit
  | .stop => .blocked "module driver is idle"
  | .root => changeState fun s => ModuleTree.start ctx s ctx.root
  | .job job rest =>
    (changeState fun s => some (pop s rest)).bind fun _ =>
      changeState fun s => react ctx s job

theorem turn_iff (chosen : Turn) : Models sys (turn ctx chosen) (fun s => progress ctx s chosen) := by
  cases chosen with
  | stop =>
    intro a b x y
    constructor
    · intro h; cases h
    · rintro ⟨bad,_⟩; cases bad
  | root => exact ModuleStep.step (f := fun s => ModuleTree.start ctx s ctx.root)
  | job job rest =>
    exact Models.next (ModuleStep.step (f := fun s => some (pop s rest)))
      (ModuleStep.step (f := fun s => react ctx s job))

def loop (ctx : Context) : Nat → Plan (World × W) Q R Unit
  | 0 => .blocked "module turn budget exhausted"
  | n+1 => .read fun cur =>
    match pick ctx cur.1 with
    | .stop => .done ()
    | selected => (turn ctx selected).bind fun _ => loop ctx n

theorem loop_iff (n : Nat) : Models sys (loop ctx n) (drive ctx n) := by
  induction n with
  | zero =>
    intro a b x y
    constructor
    · intro h; cases h
    · rintro ⟨bad,_⟩; cases bad
  | succ n ih =>
    intro a b x y
    rw [loop,Runs.read_iff,drive]
    dsimp only
    cases h : pick ctx a with
    | stop => exact ModuleStep.idle
    | root => exact Models.next (turn_iff (ctx := ctx) .root) ih
    | job j rest => exact Models.next (turn_iff (ctx := ctx) (.job j rest)) ih

theorem covers (h : Drives ctx s t) : ∃ fuel, drive ctx fuel s = some t := by
  induction h with
  | stop stop => exact ⟨1,by rw [drive,stop]⟩
  | @step _ chosen _ _ pickStep effect _ ih =>
    obtain ⟨fuel,done⟩ := ih
    refine ⟨fuel+1,?_⟩
    rw [drive,pickStep]
    cases chosen with
    | stop => cases effect
    | root | job =>
      dsimp only
      rw [effect]
      exact done

def Terminal (sys : System (World × W) Q R) (w : W) (ctx : Context) (s t : World) : Prop :=
  ∃ fuel, Runs sys (loop ctx fuel) (s,w) () (t,w)

theorem terminal_iff : Terminal sys w ctx s t ↔ Drives ctx s t := by
  constructor
  · rintro ⟨fuel,run⟩
    exact driven ((loop_iff fuel).mp run).1
  · intro h
    obtain ⟨fuel,run⟩ := covers h
    exact ⟨fuel,(loop_iff fuel).mpr ⟨run,rfl⟩⟩

theorem unique {u : World} (p : Terminal sys w ctx s t) (q : Terminal sys z ctx s u) :
    t = u := (terminal_iff.mp p).unique (terminal_iff.mp q)

end JsProof.JSCert.Registered.ModuleTurns

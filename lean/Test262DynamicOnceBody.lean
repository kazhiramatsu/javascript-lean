import Test262DynamicOnceCounter
import Test262ModuleGlobalRead

/-!
ModuleEffects links the single module, creates its lexical environment and threads the actual state through the body. The Script global store is supplied separately. In the self-importing Script case the fresh Module binds its own isFirstScript cell after reading the existing global property, and its chain has no observer. The fixture uses the existing module-global conditional and assignment machine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOnce
open Values
open ModuleGlobal (standard)
open ModuleLive (Env)

inductive Op where
  | shared (a : ModuleGlobal.Action)
  | sample (key : String)
  | bump (key : String) (guarded : Bool)
  | chain (guarded : Bool)
  deriving Repr

def Op.project : Op → ModuleLive.Cmd
  | .shared a => a.project
  | .sample _ => .declaration "isFirstScript" (.variable none)
  | .bump .. => .empty
  | .chain true => .declaration "p" (.variable none)
  | .chain false => .empty

structure Body where
  name : String
  ops : List Op
  deriving Repr

def Body.project (b : Body) : ModuleLive.UnitSource := ⟨b.name,b.ops.map Op.project⟩

def counted (name key : String) (guarded : Bool) : Body :=
  ⟨name,[.shared (.capture "global" .helper)] ++
    (if guarded then [.sample key] else []) ++ [.bump key guarded,.chain guarded]⟩

-- The supplied module has one default export, a non-strict Function
-- call obtaining the global object and two guarding branches. Both
-- branch conditions must be false for ordinary evaluation to complete.
def fixture (key : String) (expected : Nat) : List ModuleGlobal.Action :=
  [.core (.declaration "*default*" (.lexical true (.literal .null))),
   .core (.publish "*default*" "default"),.capture "global" .functionCall,
   .test (.alias "global") key .falsy,
   .write (.alias "global") key (.literal (number expected)),
   .test (.alias "global") key (.strict (number expected))]

def body (k : Profile) (name : String) (p : Client) : Body :=
  match k with
  | .dependency => ⟨name,(fixture p.property p.expected).map Op.shared⟩
  | .moduleSelf => counted name p.property false
  | .scriptSelf => counted name p.property true

structure World where
  global : ModuleGlobal.World
  listeners : List Bool
  deriving Repr

def flag (owner : String) (w : World) : Option Bool := do
  let .value (.scalar (.flag first)) ← ModuleLive.get w.global.locals ⟨owner,"isFirstScript"⟩
    | none
  return first

def step (db : Modules.Table) (owner : String) (w : World) : Op → Option World
  | .shared a => do
    let next ← ModuleGlobal.step standard db owner w.global a
    return {w with global := next}
  | .sample key => do
    let next ← ModuleGlobal.access standard owner w.global (.alias "global")
    let first ← initial key next.props
    let locals ← ModuleLive.normal
      (ModuleLive.setValue next.locals ⟨owner,"isFirstScript"⟩ (.scalar (.flag first)))
    return {w with global := {next with locals}}
  | .bump key guarded => do
    let next ← ModuleGlobal.access standard owner w.global (.alias "global")
    guard (safe key)
    let first ← if guarded then flag owner w else initial key next.props
    let (_,props) ← conditional key next.props first
    return {w with global := {next with props}}
  | .chain guarded => do
    -- The listener bit and lane position record the chain stored in p.
    -- The promise never participates in an ordinary scalar operation.
    let observe ← if guarded then flag owner w else pure true
    return {w with listeners := w.listeners ++ [observe]}

def model (s : Start) : ModuleEffects.Model Body Op World :=
  ⟨Body.project,Body.ops,fun locals => ⟨⟨locals,s.props,s.helpers⟩,s.listeners⟩,step⟩

def execute (k : Profile) (name : String) (p : Client) :=
  ModuleEffects.complete (model (before p.property k)) [body k name p] name

def Ran (k : Profile) (name : String) (p : Client) :=
  ModuleEffects.Evaluated (model (before p.property k)) [body k name p] name

theorem ran {k name p w} (h : execute k name p = some w) : Ran k name p w :=
  ModuleEffects.complete_sound _ h

theorem unique {k name p s t} (first : Ran k name p s) (second : Ran k name p t) : s = t :=
  ModuleEffects.Evaluated.unique _ first second

def namespaceTable (k : Profile) (name : String) (p : Client) :=
  ModuleLive.database [(body k name p).project]

def Profile.listeners : Profile → List Bool
  | .scriptSelf => [true,false]
  | _ => [true]

def Profile.helpers : Profile → Nat
  | .scriptSelf => 2
  | _ => 1

def Profile.value (p : Client) : Profile → Datum
  | .dependency => number p.expected
  | .moduleSelf => number 1
  | .scriptSelf => number 2

structure Effects (k : Profile) (name : String) (p : Client) (w : World) : Prop where
  initial : script k p.property = some (before p.property k)
  ran : Ran k name p w
  helperCount : w.global.helpers = k.helpers
  observes : w.listeners = k.listeners
  noThen : ModuleLive.lookup (namespaceTable k name p) name "then" = some .absent
  namespaceValue : ModuleLive.get w.global.locals ⟨name,ModuleLive.namespaceKey⟩ =
    some (.value (.space name))
  post : ModuleGlobal.readData p.property w.global.props = some (k.value p)
  expected : Harness.same (k.value p) (number p.expected) = true

def verify (k : Profile) (name : String) (p : Client) (w : World) : Bool :=
  decide (w.global.helpers = k.helpers) && decide (w.listeners = k.listeners) &&
  decide (ModuleLive.lookup (namespaceTable k name p) name "then" = some .absent) &&
  decide (ModuleLive.get w.global.locals ⟨name,ModuleLive.namespaceKey⟩ =
    some (.value (.space name))) &&
  decide (ModuleGlobal.readData p.property w.global.props = some (k.value p)) &&
  Harness.same (k.value p) (number p.expected)

def checkBody (k : Profile) (name : String) (p : Client) : Bool :=
  (execute k name p).any (verify k name p)

theorem effects {k name p} (ok : checkBody k name p = true) :
    ∃ w, execute k name p = some w ∧ Effects k name p w := by
  unfold checkBody at ok
  cases h : execute k name p with
  | none => rw [h] at ok; cases ok
  | some w =>
    rw [h] at ok
    change verify k name p w = true at ok
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨helpers,order⟩,absent⟩,space⟩,value⟩,expected⟩ := ok
    exact ⟨w,rfl,before_module k p.property,ran h,of_decide_eq_true helpers,
      of_decide_eq_true order,of_decide_eq_true absent,of_decide_eq_true space,
      of_decide_eq_true value,expected⟩

theorem Effects.assertion {k name p w} (ok : Effects k name p w) :
    ModuleGlobal.observe w.global.props p.property (.same (number p.expected)) = some true := by
  rw [ModuleGlobal.observe,ok.post,Option.bind_eq_bind,Option.bind_some]
  exact congrArg some ok.expected

end JsProof.Test262.DynamicOnce

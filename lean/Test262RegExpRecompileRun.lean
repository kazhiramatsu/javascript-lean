import Test262RegExpRecompileWrite

/-! Script execution is sequential, including heap changes on
assert.throws paths. Each later operation rechecks its receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpRecompile
open Objects
open RegExpMatch (resolve Resolved resolved)
open RegExpSetSite (Literal)

inductive Action where
  | position (n : Nat)
  | lock (n : Nat)
  | compare (k : Projection) (x : Literal)
  | inspect (q : RegExpCell.Query)
  deriving Lean.ToExpr

def Action.before : Action → List RegExpMatch.Lookup
  | .lock _ => definePath
  | _ => []

def perform (m : Machine) (i : ObjectId) : Action → Option Machine
  | .position n => position m i n
  | .lock n => lock m i n
  | .compare k x => compareProperty m i k x
  | .inspect q => inspect m i q

inductive Effect (m : Machine) (i : ObjectId) : Action → Machine → Prop where
  | position : Positioned m i n t → Effect m i (.position n) t
  | lock : Locked m i n t → Effect m i (.lock n) t
  | compare : Compared m i k x t → Effect m i (.compare k x) t
  | inspect : Inspected m i q t → Effect m i (.inspect q) t

theorem performed (ok : perform m i a = some t) : Effect m i a t := by
  cases a with
  | position => exact .position (positioned ok)
  | lock => exact .lock (locked ok)
  | compare => exact .compare (compared ok)
  | inspect => exact .inspect (inspected ok)

inductive Command where
  | invoke (pattern : Pattern) (flags : Option Values.Text) (goal : Expect)
  | action (a : Action)
  deriving Lean.ToExpr

def step (name : String) (i : ObjectId) (m : Machine) : Command → Option Machine
  | .invoke p f goal => invoke m name i p f goal
  | .action a => if resolve m.heap a.before && (RegExpBirth.lookup name i).check m.heap then
      perform m i a else none

inductive Step (name : String) (i : ObjectId) (m : Machine) : Command → Machine → Prop where
  | invoke : Invoked m name i p f goal t → Step name i m (.invoke p f goal) t
  | action : Resolved m.heap a.before → (RegExpBirth.lookup name i).Read m.heap →
      Effect m i a t → Step name i m (.action a) t

theorem stepped (ok : step name i m cmd = some t) : Step name i m cmd t := by
  cases cmd with
  | invoke => exact .invoke (invoked ok)
  | action =>
    rw [step] at ok
    split at ok
    next good =>
      obtain ⟨path,bound⟩ := Bool.and_eq_true_iff.mp good
      exact .action (resolved path) (RegExpMatch.Lookup.read bound) (performed ok)
    next => cases ok

def execute (name : String) (i : ObjectId) : Machine → List Command → Option Machine
  | m,[] => some m
  | m,c :: rest => do execute name i (← step name i m c) rest

inductive Ran (name : String) (i : ObjectId) : Machine → List Command → Machine → Prop where
  | done : Ran name i m [] m
  | next : Step name i m c t → Ran name i t cs u → Ran name i m (c :: cs) u

theorem executed (ok : execute name i m cs = some t) : Ran name i m cs t := by
  induction cs generalizing m with
  | nil => cases ok;exact .done
  | cons c cs ih =>
    rw [execute] at ok
    obtain ⟨_,run,more⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped run) (ih more)

structure Program where
  name : String
  source : Literal
  commands : List Command
  deriving Lean.ToExpr

def dispatch (p : Program) : Option Machine := do
  let (i,m) ← start p.name p.source
  execute p.name i m p.commands

def Verified (p : Program) :=
  ∃ i m t, Started p.name p.source i m ∧ Ran p.name i m p.commands t

def check (p : Program) := (dispatch p).isSome

theorem verified (ok : check p = true) : Verified p := by
  cases run : dispatch p with
  | none => rw [check,run] at ok;cases ok
  | some t =>
    obtain ⟨⟨i,m⟩,hit,steps⟩ := Assign.bind_some_iff.mp run
    exact ⟨i,m,t,started hit,executed steps⟩

end JsProof.Test262.RegExpRecompile

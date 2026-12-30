import Test262RegExpCompileCommitFields

/-! Reuse the closed global declaration, descriptors and test invocations.
Keep the state after each failure as the exact input of its successor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpCompileCommit
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpFlags (Flag)
open RegExpRecompile (Machine Parsed runtime)
open Objects.RegExpRecompile (Compiled)
open RegExpRecompile (Action Started start started)
open RegExpSetSite (Literal)

inductive Command where
  | inspect (q : RegExpCell.Query)
  | property (f : Flag) (b : Bool)
  | descriptor (b : Bool)
  | recompile (s : Text) (f : Option Text)
  deriving Lean.ToExpr

def step (name : String) (i : ObjectId) (m : Machine) : Command → Option Machine
  | .inspect q => RegExpRecompile.step name i m (.action (.inspect q))
  | .property f b => if (RegExpBirth.lookup name i).check m.heap then flag i m f b else none
  | .descriptor b =>
      if resolve m.heap path && (RegExpBirth.lookup name i).check m.heap then writable i m b else none
  | .recompile s f => changePattern name i s f m

inductive Step (name : String) (i : ObjectId) (m : Machine) : Command → Machine → Prop
  | inspect : RegExpRecompile.Step name i m (.action (.inspect q)) t → Step name i m (.inspect q) t
  | property : (RegExpBirth.lookup name i).Read m.heap → FlagRead i m f b → Step name i m (.property f b) m
  | descriptor : Resolved m.heap path → (RegExpBirth.lookup name i).Read m.heap →
      DescriptorRead i m b t → Step name i m (.descriptor b) t
  | recompile : Changed name i s f m t → Step name i m (.recompile s f) t

theorem stepped (ok : step name i m cmd = some t) : Step name i m cmd t := by
  cases cmd with
  | inspect => exact .inspect (RegExpRecompile.stepped ok)
  | property =>
    rw [step] at ok
    split at ok
    next yes =>
      obtain ⟨read,rfl⟩ := flagRead ok
      exact .property (Lookup.read yes) read
    next => cases ok
  | descriptor =>
    rw [step] at ok
    split at ok
    next yes =>
      obtain ⟨seen,receiver⟩ := Bool.and_eq_true_iff.mp yes
      exact .descriptor (resolved seen) (Lookup.read receiver) (descriptorRead ok)
    next => cases ok
  | recompile => exact .recompile (changed ok)

def run (name : String) (i : ObjectId) : Machine → List Command → Option Machine
  | m,[] => some m
  | m,c :: cs => do run name i (← step name i m c) cs

inductive Trace (name : String) (i : ObjectId) : Machine → List Command → Machine → Prop
  | nil : Trace name i m [] m
  | cons : Step name i m x t → Trace name i t xs u → Trace name i m (x::xs) u

theorem traced (ok : run name i m cs = some t) : Trace name i m cs t := by
  induction cs generalizing m with
  | nil => cases ok; exact .nil
  | cons c cs ih =>
    rw [run] at ok
    obtain ⟨_,first,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih tail)

structure Program where
  name : String
  literal : Literal
  index : Nat
  commands : List Command
  deriving Lean.ToExpr

def dispatch (p : Program) : Option Machine := do
  let (i,m) ← start p.name p.literal
  let h ← RegExpRecompile.step p.name i m (.action (.lock p.index))
  run p.name i h p.commands

def check (p : Program) := (dispatch p).isSome

def Verified (p : Program) :=
  ∃ i m h t, Started p.name p.literal i m ∧
    RegExpRecompile.Step p.name i m (.action (.lock p.index)) h ∧
    Trace p.name i h p.commands t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hr : dispatch p with
  | none => rw [hr] at ok; cases ok
  | some t =>
    unfold dispatch at hr
    obtain ⟨⟨j,m⟩,hit,tail⟩ := Assign.bind_some_iff.mp hr
    obtain ⟨u,locked,done⟩ := Assign.bind_some_iff.mp tail
    exact ⟨j,m,u,t,started hit,RegExpRecompile.stepped locked,traced done⟩

end JsProof.Test262.RegExpCompileCommit

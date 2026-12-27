import Test262UsingDraftModel
import Test262ForOfUsingIteration
import Test262ForOfArraySteps

/-!
Draft-only. Distinguish the instantiation of an uncalled async
function from a call to it. The synchronous forms use null resources,
so the empty disposal stack preserves a normal or break completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UsingOf
open Completions
open GeneratorMeta (ascii)

inductive Body where
  | declarations
  | forOf
  deriving DecidableEq, Lean.ToExpr

def prior (strict : Bool) : Option Scalar :=
  if strict then some (.text (ascii "use strict")) else none

def declare (strict : Bool) : Action :=
  (Flat.mk (prior strict) (.factory .asyncFunction "f")).eval

theorem declaration (s : State) (strict : Bool) :
    declare strict s = some (⟨.normal,prior strict⟩,s.declare "f" .asyncFunction) ∧
    Completions.lookup "f" (s.declare "f" .asyncFunction).env = some (.closure .asyncFunction s.serial) :=
  (hoisted s (prior strict) "f" .asyncFunction (by decide)).2

/-- A separate conditional claim for the empty iterable. No iterator
is acquired during declaration instantiation itself. -/
theorem if_invoked (h : ForOf.Lexical.Memory) (old : ForOf.Lexical.Environment) :
    (let o := Objects.Arrays.build (some 1) 0 []
     ForOf.Sparse.Literal [] o ∧ ForOf.Sparse.Pull .direct o 0 (.done,ForOf.Sparse.realm o)) ∧
    ForOf.Using.History .async old h [] h [] [] := by
  refine ⟨⟨rfl,.endOf (w := true) ?_ (Nat.le_refl 0)⟩,.done⟩
  exact (rfl : Objects.Arrays.lengthOf (Objects.Arrays.build (some 1) 0 []) = some (0,true))

def binding (name : String) : Binding := ⟨name,some .null⟩

def block (strict two : Bool) : UsingDraft.Program :=
  ⟨prior strict,binding "x",if two then [binding "y"] else []⟩

def inBlock (action : Action) : Action := fun outside => do
  let (completion,inside) ← action {outside with env := []}
  pure (completion,{inside with env := outside.env})

theorem local_only {s t : State} {c : Completions.Completion} {action : Action}
    (ok : inBlock action s = some (c,t)) : t.env = s.env := by
  unfold inBlock at ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := GeneratorMeta.unpack ok
  cases ok
  rfl

theorem block_clean {strict two s t c}
    (ok : inBlock (block strict two).eval s = some (c,t)) :
    t.env = s.env ∧ c = ⟨.normal,prior strict⟩ ∧
      UsingDraft.admitted (block strict two).items := by
  refine ⟨local_only ok,?_⟩
  unfold inBlock at ok
  obtain ⟨⟨_,_⟩,inner,ok⟩ := GeneratorMeta.unpack ok
  cases ok
  obtain ⟨out,good,_⟩ := UsingDraft.completion inner
  exact ⟨out,good⟩

def immediate (name : String) : Action := fun s => do
  let frame ← reserveAll true s [binding name]
  let (inside,stack) ← UsingDraft.prepare frame ([] : List Unit) [binding name]
  let abrupt := Completion.withUndefined ⟨.stop none,none⟩
  let c ← UsingDraft.dispose abrupt stack
  pure (c.finishBreak,inside)

theorem abrupt_clean (s : State) (name : String) :
    inBlock (immediate name) s =
      some (undefined,{s with log := (s.log ++ [.reserve name .uninitialized]) ++
        [.write name (.data .null)]}) := by
  let frame : State := {s with env := [(name,.uninitialized)], log := s.log ++ [.reserve name .uninitialized]}
  have present : (Completions.lookup name frame.env).isSome = true := by
    change (Completions.lookup name [(name,.uninitialized)]).isSome = true
    rw [Completions.lookup,ite_eq_left rfl]
    rfl
  have written : frame.write name .null = some (frame.install name (.data .null)) := by
    rw [State.write,present]
    rfl
  have prepared : UsingDraft.prepare frame ([] : List Unit) [binding name] =
      some (frame.install name (.data .null),[]) := by
    change (frame.write name .null >>= fun t => some (t,([] : List Unit))) = _
    rw [written]
    rfl
  have immediateRun : immediate name {s with env := []} =
      some (undefined,frame.install name (.data .null)) := by
    change (UsingDraft.prepare frame ([] : List Unit) [binding name] >>= fun pair =>
      UsingDraft.dispose (Completions.Completion.withUndefined ⟨.stop none,none⟩) pair.2 >>=
        fun c => some (c.finishBreak,pair.1)) = _
    rw [prepared]
    rfl
  rw [inBlock,immediateRun]
  rfl

def both : Action := fun s => do
  let (first,t) ← inBlock (immediate "x") s
  let (second,u) ← inBlock (immediate "of") t
  pure (append first second,u)

theorem both_clean (s : State) :
    ∃ t, both s = some (undefined,t) ∧ t.env = s.env ∧
      t.log = (((s.log ++ [.reserve "x" .uninitialized]) ++ [.write "x" (.data .null)]) ++
        [.reserve "of" .uninitialized]) ++ [.write "of" (.data .null)] := by
  unfold both
  rw [abrupt_clean]
  dsimp only [Bind.bind,Option.bind]
  rw [abrupt_clean]
  exact ⟨_,rfl,rfl,rfl⟩

end JsProof.Test262.UsingOf

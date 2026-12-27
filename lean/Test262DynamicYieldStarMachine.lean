import Test262DynamicYieldStarRead
import Test262DynamicDormantMachine

/-!
Declaration instantiation, calling the generator and pulling it are separate transitions. Only the declaration is executable in the accepted Script. The extra instructions describe a counterfactual normal consumer of the resulting closure, with unmodified dense array iteration and an arbitrary external host.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicYieldStar
open Values

inductive Cursor where
  | active (start : Bool) (rest : List Text)
  | completed
  deriving Repr

-- Host returns the next external state after dispatch to
-- HostLoadImportedModule. A missing transition is unsupported.
abbrev Host (α : Type) := Text → α → Option α

def missing : Text := (bytes "undefined").map Char.toNat

def pull {α} (host : Host α) (s : α) :
    Cursor → Option (Option Text × Cursor × α)
  | .active _ (x::xs) => some (some x,.active false xs,s)
  | .active _ [] => do
    -- The array iterator's terminal value supplies the specifier.
    -- ImportCall creates its capability only after operand evaluation.
    let t ← host missing s
    pure (none,.completed,t)
  | .completed => some (none,.completed,s)

def yields {α} (host : Host α) :
    Nat → Cursor → α → Option (List Text × Cursor × α)
  | 0,it,s => some ([],it,s)
  | n+1,it,s => do
    let (some x,more,t) ← pull host s it | none
    let (xs,endIt,u) ← yields host n more t
    pure (x::xs,endIt,u)

-- All prefixes, including the last yielded element, leave the host
-- state unchanged. A further normal next() is required for dispatch.
theorem through {α} (host : Host α) (s : α) (front tail : List Text) (start : Bool) :
    yields host front.length (.active start (front ++ tail)) s =
      some (front,.active (front.isEmpty && start) tail,s) := by
  induction front generalizing start with
  | nil => rfl
  | cons x xs ih =>
    change (do
      let (more,it,t) ← yields host xs.length (.active false (xs ++ tail)) s
      pure (x::more,it,t)) = _
    rw [ih,Bool.and_false]
    rfl

theorem dispatch {α} (host : Host α) (s : α) (xs : List Text) (start : Bool) :
    (do
      let (_,it,t) ← yields host xs.length (.active start xs) s
      pull host t it) =
    (do
      let u ← host missing s
      pure (none,.completed,u)) := by
  have before := through host s xs [] start
  rw [List.append_nil] at before
  rw [before]
  rfl

theorem finished {α} (host : Host α) (s : α) :
    pull host s .completed = some (none,.completed,s) := rfl

structure Global where
  strict : Bool
  function : Option Declaration := none
  iterator : Option Cursor := none
  result : Option DynamicDormant.Result := none
  deriving Repr

def initial (strict : Bool) : Global :=
  {strict,result := (DynamicDormant.initial strict).completion}

def ready (strict : Bool) (d : Declaration) :=
  {initial strict with function := some d}

inductive Instruction where
  | declare (d : Declaration)
  | invoke (name : String)
  | next

def step {α} (host : Host α) (g : Global) (s : α) :
    Instruction → Option (Global × α)
  | .declare d => do
    guard g.function.isNone
    pure ({g with function := some d},s)
  | .invoke name => do
    let d ← g.function
    guard (name = d.binding)
    guard g.iterator.isNone
    pure ({g with iterator := some (.active true d.items)},s)
  | .next => do
    let it ← g.iterator
    let (_,more,t) ← pull host s it
    pure ({g with iterator := some more},t)

def execute {α} (host : Host α) (g : Global) (s : α) :
    List Instruction → Option (Global × α)
  | [] => some (g,s)
  | op :: tail => do
    let (next,t) ← step host g s op
    execute host next t tail

def code (d : Declaration) : List Instruction := [.declare d]

theorem registered {α} (host : Host α) (s : α) (strict : Bool) (d : Declaration) :
    execute host (initial strict) s (code d) = some (ready strict d,s) := rfl

theorem invoked {α} (host : Host α) (s : α) (strict : Bool) (d : Declaration) :
    execute host (initial strict) s (code d ++ [.invoke d.binding]) =
      some ({ready strict d with iterator := some (.active true d.items)},s) := by
  change (do
    let (g,t) ← step host (ready strict d) s (.invoke d.binding)
    pure (g,t)) = _
  have h : step host (ready strict d) s (.invoke d.binding) =
      some ({ready strict d with iterator := some (.active true d.items)},s) := by
    unfold step ready
    dsimp only
    refine Objects.Assign.bind_some_iff.mpr ⟨_,rfl,?_⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨(),by unfold guard;rw [ite_eq_left rfl];rfl,rfl⟩
  rw [h]
  rfl

end JsProof.Test262.DynamicYieldStar

import Test262RegExpFunctionCall

/-! Comparing test with exec evaluates the argument twice and carries
the first match's lastIndex and allocations into the second call. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFunction
open Objects
open StringScripts (World)
open RegExpCursor (Context)

def execute (p : Program) (c : Context) (h : World) : Expect → Option World
  | .miss => do
    let (a,t) ← call p c .exec h
    if a = none then some t else none
  | .test want => do
    let (a,t) ← call p c .test h
    if a.isSome = want then some t else none
  | .compare => do
    let (a,u) ← call p c .test h
    let (b,t) ← call p c .exec u
    if a.isSome = b.isSome then some t else none

theorem nonNull (a : RegExpCore.AnswerId) :
    (RegExpUnit.external a ≠ .primitive .null) ↔ a.isSome = true := by
  cases a with
  | none => exact ⟨fun bad => False.elim (bad rfl),fun bad => by cases bad⟩
  | some => exact ⟨fun _ => rfl,fun _ bad => by cases bad⟩

inductive Observed (p : Program) (c : Context) (h : World) : Expect → World → Prop
  | miss : Called p c .exec h none t → Observed p c h .miss t
  | test : Called p c .test h a t → Observed p c h (.test a.isSome) t
  | compare : Called p c .test h a u → Called p c .exec u b t →
      (a.isSome = true ↔ RegExpUnit.external b ≠ .primitive .null) →
      Observed p c h .compare t

theorem observed (ok : execute p c h what = some t) : Observed p c h what t := by
  cases what with
  | miss =>
    obtain ⟨⟨a,u⟩,ran,done⟩ := Assign.bind_some_iff.mp ok
    dsimp only at done
    split at done
    next eq => cases eq;cases done;exact .miss (called ran)
    next => cases done
  | test want =>
    obtain ⟨⟨a,u⟩,ran,done⟩ := Assign.bind_some_iff.mp ok
    dsimp only at done
    split at done
    next eq => cases eq;cases done;exact .test (called ran)
    next => cases done
  | compare =>
    obtain ⟨⟨a,u⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨b,v⟩,second,done⟩ := Assign.bind_some_iff.mp rest
    dsimp only at done
    split at done
    next eq =>
      cases done
      exact .compare (called first) (called second) (by rw [eq,nonNull])
    next => cases done

def run (p : Program) : Option World := do
  let (c,h) ← start p
  execute p c h p.expected

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ c h t, Ready p c h ∧ Observed p c h p.expected t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases eq : run p with
  | none => rw [eq] at ok;cases ok
  | some t =>
    obtain ⟨⟨c,h⟩,entered,rest⟩ := Assign.bind_some_iff.mp eq
    exact ⟨c,h,t,ready entered,observed rest⟩

end JsProof.Test262.RegExpFunction

import Test262StringRawGetterReplace

/-! Each assertion starts from the heap with its newly defined getter.
Its allocated, caught error remains in the state used by the next row. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringRawGetter
open StringScripts (World)
open Values (Text)

inductive Step where
  | observe (s : Slot) (want : StringCodes.Expected)
  | replace (site : Site) (text : Text)
  deriving Repr, Lean.ToExpr

def step (h : World) (name : String) : Step → Option World
  | .observe s want => do
    let r ← install h name s
    inspect r name s want
  | .replace site v => replace h name site v

inductive Stepped (h : World) (name : String) : Step → World → Prop where
  | observe : Defined h name s r → Inspected r name s want t →
    Stepped h name (.observe s want) t
  | replace : Replaced h name site v t → Stepped h name (.replace site v) t

theorem stepped (ok : step h name x = some t) : Stepped h name x t := by
  cases x with
  | observe =>
    obtain ⟨r,defn,obs⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .observe (defined defn) (inspected obs)
  | replace => exact .replace (replaced ok)

def run (name : String) (h : World) : List Step → Option World
  | [] => some h
  | x::xs => do
    let t ← step h name x
    run name t xs

inductive Ran (name : String) : World → List Step → World → Prop where
  | done : Ran name h [] h
  | more : Stepped h name x t → Ran name t xs u → Ran name h (x::xs) u

theorem ran (ok : run name h xs = some u) : Ran name h xs u := by
  induction xs generalizing h with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨t,first,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .more (stepped first) (ih rest)

structure Program where
  name : String
  init : StringRaw.Template
  steps : List Step
  deriving Repr, Lean.ToExpr

def execute (p : Program) : Option World := do
  let h ← StringRaw.step initial (.bind p.name p.init)
  run p.name h p.steps

def Verified (p : Program) :=
  ∃ h t, StringRaw.Step initial (.bind p.name p.init) h ∧ Ran p.name h p.steps t

def check (p : Program) := (execute p).isSome

theorem verified (ok : check p = true) : Verified p := by
  cases e : execute p with
  | none => rw [check,e] at ok; cases ok
  | some t =>
    obtain ⟨h,first,rest⟩ := Objects.Assign.bind_some_iff.mp e
    exact ⟨h,t,StringRaw.stepped first,ran rest⟩

end JsProof.Test262.StringRawGetter

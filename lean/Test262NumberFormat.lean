import Test262NumberFormatCheck

/-!
The same verified trace applies to both strictness modes. All writes
target declared mutable bindings. The only unbound assignment shape
requires an abrupt right-hand side, before any PutValue.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)

def startState : Bool → Option (Option Layout × World)
  | false => some (none,realm)
  | true => do
    let (c,h) ← ClassBoxed.prepare .number "N" realm
    return (some c,h)

def Started (cls : Option Layout) (h : World) : Bool → Prop
  | false => cls = none ∧ h = realm
  | true => ∃ c, cls = some c ∧ ClassBoxed.Prepared .number "N" realm c h

def execute (cls : Option Layout) (h : World) : List Command → Option World
  | [] => some h
  | cmd::rest => do execute cls (← run cls h cmd) rest

inductive Steps (cls : Option Layout) : World → List Command → World → Prop where
  | nil : Steps cls h [] h
  | next : Step cls h t cmd → Steps cls t rest z → Steps cls h (cmd::rest) z

def Program.run (p : Program) : Option World := do
  let (cls,h) ← startState p.derived
  execute cls h p.commands

def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) (z : World) :=
  ∃ cls h, Started cls h p.derived ∧ Steps cls h p.commands z

variable {cls : Option Layout} {h z : World} {derived : Bool} {cmds : List Command} {p : Program}

theorem startState_iff : startState derived = some (cls,h) ↔ Started cls h derived := by
  cases derived with
  | false => exact ⟨by intro ok;cases ok;exact ⟨rfl,rfl⟩,by rintro ⟨rfl,rfl⟩;rfl⟩
  | true =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,ready,done⟩ := unpack ok
      cases done
      exact ⟨_,rfl,ClassBoxed.prepared_iff.mp ready⟩
    · rintro ⟨_,rfl,ready⟩
      exact repack (ClassBoxed.prepared_iff.mpr ready) rfl

theorem steps_iff : execute cls h cmds = some z ↔ Steps cls h cmds z := by
  constructor
  · intro ok
    induction cmds generalizing h with
    | nil => cases ok;exact .nil
    | cons _ _ ih =>
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .next (step_iff.mp first) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next first _ rest => exact repack (step_iff.mpr first) rest

theorem run_iff : p.run = some z ↔ Passed p z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,ready,ran⟩ := unpack ok
    exact ⟨_,_,startState_iff.mp ready,steps_iff.mp ran⟩
  · rintro ⟨_,_,ready,ran⟩
    exact repack (startState_iff.mpr ready) (steps_iff.mpr ran)

theorem check_iff : p.both = true ↔ ∃ z, Passed p z := by
  rw [Program.both]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok;cases ok
    | some z => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨_,done⟩
    rw [run_iff.mpr done];rfl

theorem Passed.unique (a : Passed p h) (b : Passed p z) : h = z :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p z

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := check_iff.mp checked
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex mode,read,ran⟩
end JsProof.Test262.NumberFormat

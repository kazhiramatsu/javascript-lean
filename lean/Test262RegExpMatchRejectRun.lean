import ObjectRegExpMatchEarly
import Test262RegExpMatchGate

/-! These probes stop before construction. The proof quantifies over
every implementation of the later Construct operation. The heap after
each caught TypeError is the input to the following assignment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatchReject
open Objects
open RegExpMatch
open StringScripts (World Atom)

structure Probe where
  value : Atom
  expectsTypeError : Bool
  deriving Lean.ToExpr

structure Program where
  gate : Gate
  subject : Values.Text
  items : List Probe
  deriving Lean.ToExpr

def Program.ops (p : Program) := operations p.gate.scope none (fun _ _ _ _ => none)

def step (p : Program) (h : World) (x : Probe) : Option World := do
  if p.gate.prepare h then
    let (v,u) ← StringScripts.atom x.value h
    let t ← assign u v p.gate
    if resolve t p.gate.lookup then
      let (.typeError,w) ← RegExpMatchAll.run (RegExpMatchAll.early p.ops)
        t (p.gate.target v) (.primitive (.text p.subject)) | none
      if x.expectsTypeError then return w
  none

def Checked (p : Program) (h : World) (x : Probe) (w : World) :=
  Resolved h p.gate.before ∧ ∃ v u t, StringScripts.atom x.value h = some (v,u) ∧
    Assigned u v p.gate t ∧ Resolved t p.gate.lookup ∧ x.expectsTypeError = true ∧
    ∀ build : Construct, RegExpMatchAll.Applied (operations p.gate.scope none build)
      t (p.gate.target v) (.primitive (.text p.subject)) (.typeError,w)

theorem checked (ok : step p h x = some w) : Checked p h x w := by
  unfold step at ok
  split at ok
  next ready =>
    obtain ⟨⟨v,u⟩,atom,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨t,write,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next found =>
      obtain ⟨⟨c,z⟩,hit,rest⟩ := Assign.bind_some_iff.mp rest
      cases c with
      | normal | throwValue => cases rest
      | typeError =>
        dsimp only at rest
        split at rest
        next yes =>
          cases rest
          exact ⟨prepared ready,v,u,t,atom,assigned write,resolved found,yes,
            fun build => RegExpMatchAll.run_iff.mp (RegExpMatchAll.independent hit build)⟩
        next => cases rest
    next => cases rest
  next => cases ok

def run (p : Program) : World → List Probe → Option World
  | h,[] => some h
  | h,x :: xs => (step p h x).bind fun t => run p t xs

inductive Trace (p : Program) : World → List Probe → World → Prop where
  | nil : Trace p h [] h
  | cons : Checked p h x t → Trace p t xs u → Trace p h (x :: xs) u

theorem traced (ok : run p h xs = some t) : Trace p h xs t := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨u,hit,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (checked hit) (ih rest)

def check (p : Program) :=
  Strings.allowed p.subject && ((begin p.gate).bind fun h => run p h p.items).isSome

def Verified (p : Program) :=
  Values.Text.Representable p.subject ∧ ∃ h t, Began p.gate h ∧ Trace p h p.items t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨valid,ran⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨Strings.allowed_iff.mp valid,?_⟩
  cases hit : (begin p.gate).bind (fun h => run p h p.items) with
  | none => rw [hit] at ran;cases ran
  | some t =>
    obtain ⟨h,start,trace⟩ := Assign.bind_some_iff.mp hit
    exact ⟨h,t,began start,traced trace⟩

end JsProof.Test262.RegExpMatchReject

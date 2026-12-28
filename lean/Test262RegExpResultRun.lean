import Test262RegExpResultBox

/-! Every call resolves the current replacement method and exec
function. The callback returns the same captured result, including
its nested data object, on every call. A failed assertion cannot
supply a continuation state. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpResult
open Objects
open StringScripts (World)
open Values (Text)
open RegExpProtocol (Expected Observed observed inspect)
open RegExpMatch (resolve Resolved resolved)

structure Probe where
  subject : Text
  template : Text
  expected : Expected
  deriving Lean.ToExpr

structure Program where
  pattern : RegExpSyntax.Literal
  fields : Fields
  probes : List Probe
  deriving Lean.ToExpr

def text (s : Text) := Objects.Value.primitive (.text s)

def renderer (c : Context) :=
  RegExpReplace.render (ops c).exec box RegExpSubstitution.budget

def path (c : Context) := RegExpProtocol.Kind.replace.path c.rx

def step (c : Context) (h : World) (p : Probe) : Option World := do
  if resolve h (path c) then
    let out ← RegExpReplace.run (ops c) (renderer c) h (.object c.rx) (text p.subject)
      (text p.template)
    inspect p.expected out
  else none

def Step (c : Context) (h : World) (p : Probe) (t : World) :=
  Resolved h (path c) ∧ ∃ out,
    RegExpReplace.Executed (ops c) (renderer c) h (.object c.rx) (text p.subject)
      (text p.template) out ∧ Observed p.expected out t

theorem stepped (ok : step c h p = some t) : Step c h p t := by
  unfold step at ok
  split at ok
  next found =>
    obtain ⟨out,ran,done⟩ := Assign.bind_some_iff.mp ok
    exact ⟨resolved found,out,RegExpReplace.run_iff.mp ran,observed done⟩
  next => cases ok

def run (c : Context) : World → List Probe → Option World
  | h,[] => some h
  | h,p :: rest => (step c h p).bind fun t => run c t rest

inductive Script (c : Context) : World → List Probe → World → Prop where
  | nil : Script c h [] h
  | cons : Step c h p t → Script c t rest u → Script c h (p :: rest) u

theorem trace (ok : run c h probes = some t) : Script c h probes t := by
  induction probes generalizing h with
  | nil => cases ok;exact .nil
  | cons p rest ih =>
    rw [run] at ok
    obtain ⟨u,first,last⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih last)

def selected (p : Program) :=
  !p.pattern.flags.contains 103 && p.probes.all (fun x => accepts p.fields x.template)

def check (p : Program) : Bool :=
  selected p &&
    match setup p.pattern p.fields with
    | none => false
    | some (c,h) => (run c h p.probes).isSome

def Verified (p : Program) :=
  selected p = true ∧ ∃ c h t, Ready p.pattern p.fields c h ∧ Script c h p.probes t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨good,hit⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨good,?_⟩
  split at hit
  next => cases hit
  next c h init =>
    cases done : run c h p.probes with
    | none => rw [done] at hit;cases hit
    | some t => exact ⟨c,h,t,ready init,trace done⟩

end JsProof.Test262.RegExpResult

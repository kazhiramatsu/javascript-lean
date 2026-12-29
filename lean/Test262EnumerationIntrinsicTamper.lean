import Test262EnumerationIntrinsicEval

set_option backward.match.sparseCases false
namespace JsProof.Test262.EnumerationIntrinsic
open Objects
open BoundInvocation (key)
open DynamicFunction (globalId)
open Values (Text)

inductive Change where
  | method (m : Method)
  | object (fromGlobal : Origin) (copied : List Method)
  deriving Repr, Lean.ToExpr

structure Test where
  message : Text
  change : Change
  method : Method
  arg : Argument
  length : Nat
  deriving Repr, Lean.ToExpr

def setup (message : Text) : World :=
  {initial with extra := {callbacks := [(fake,⟨.test,message⟩)]}}

theorem trap_if_called (s : Text) (v : Objects.Value) (args : List Objects.Value) :
    let h := setup s
    (invoke fake v args h).1 = .throwValue (.object h.nodes.length) ∧
    (invoke fake v args h).2.extra.calls = [⟨fake,v,args⟩] :=
  ⟨rfl,rfl⟩

def copy (h : World) : List Method → Option World
  | [] => some h
  | m::ms => do copy (← write h fake (key m.name) (← resolve h m)) ms

inductive Copied : World → List Method → World → Prop where
  | nil : Copied h [] h
  | cons : Resolved h m v →
      Set invoke h fake (key m.name) v (.object fake) 3 (.normal true,u) →
      Copied u ms t → Copied h (m::ms) t

theorem copied {h ms t} (ok : copy h ms = some t) : Copied h ms t := by
  induction ms generalizing h with
  | nil => cases ok; exact .nil
  | cons m ms ih =>
    obtain ⟨v,read,next⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨u,set,done⟩ := Assign.bind_some_iff.mp next
    exact .cons (resolved read) (writes set) (ih done)

def change (h : World) : Change → Option World
  | .method m => do
    let .object i ← read h globalId objectKey | none
    write h i (key m.name) (.object fake)
  | .object origin methods => do
    let saved ← copy h methods
    let global ← capture origin
    write saved global objectKey (.object fake)

def Changed (h : World) (c : Change) (t : World) : Prop :=
  match c with
  | .method m => ∃ i, Reads h globalId objectKey (.object i) ∧
      Set invoke h i (key m.name) (.object fake) (.object i) 3 (.normal true,t)
  | .object origin methods => ∃ saved global, Copied h methods saved ∧
      Captures origin global ∧
      Set invoke saved global objectKey (.object fake) (.object global) 3 (.normal true,t)

theorem changed {h c t} (ok : change h c = some t) : Changed h c t := by
  cases c with
  | method =>
    obtain ⟨v,got,rest⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | object i => exact ⟨i,reads got,writes rest⟩
    | _ => cases rest
  | object =>
    obtain ⟨saved,installed,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨i,cap,wrote⟩ := Assign.bind_some_iff.mp rest
    exact ⟨saved,i,copied installed,captured cap,writes wrote⟩

def sanity (h : World) : Change → Option Objects.Value
  | .method m => resolve h m
  | .object .. => read h globalId objectKey

def Sanity (h : World) : Change → Prop
  | .method m => Resolved h m (.object fake)
  | .object .. => Reads h globalId objectKey (.object fake)

def test (p : Test) : Option World := do
  let t ← change (setup p.message) p.change
  guard (Properties.same (← sanity t p.change) (.object fake))
  let (result,out) ← measureLength t p.method p.arg
  guard (Properties.same result (.primitive (.number (.ofNat p.length))))
  guard out.extra.calls.isEmpty
  return out

def Succeeded (p : Test) (out : World) : Prop :=
  ∃ t, Changed (setup p.message) p.change t ∧ Sanity t p.change ∧
    Counted t p.method p.arg (.primitive (.number (.ofNat p.length))) out ∧
    out.extra.calls = []

theorem succeeded {p out} (ok : test p = some out) : Succeeded p out := by
  obtain ⟨t,mutated,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,observed,tail⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨same,more⟩ := DescriptorScripts.guard_then.mp tail
  obtain ⟨⟨result,u⟩,ran,last⟩ := Assign.bind_some_iff.mp more
  obtain ⟨size,finish⟩ := DescriptorScripts.guard_then.mp last
  obtain ⟨empty,eq⟩ := DescriptorScripts.guard_then.mp finish
  cases eq
  cases (Properties.same_iff _ _).mp same
  cases (Properties.same_iff _ _).mp size
  refine ⟨t,changed mutated,?_,counted ran,?_⟩
  · cases c : p.change with
    | method m => rw [c] at observed; exact resolved observed
    | object => rw [c] at observed; exact reads observed
  · cases calls : out.extra.calls with
    | nil => rfl
    | cons => rw [calls] at empty; cases empty

end JsProof.Test262.EnumerationIntrinsic

import Test262RegExpOutputSite

/-! The optional preceding test has a fresh literal and a real
receiver. Its returned boolean is discarded, its effects are not.
The next constructor starts from the resulting heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpOutput
open Objects
open Values (Text)
open StringScripts (World)
open RegExpSetSite (Literal Entered Tested createRx test)
open RegExpNameCreate (create Created)
open RegExpTemplate (Frame)
open RegExpFault (Input)

abbrev Prior := Option (Literal × Text)

def prepare : Prior → Option World
  | none => some initial
  | some (q,s) => do
    let (p,i,u) ← createRx language ⟨initial,{}⟩ q
    let (.normal _,h) ← test language p i s u.heap | none
    return h

inductive Prepared : Prior → World → Prop where
  | none : Prepared none initial
  | discard : Entered language ⟨initial,{}⟩ q p i u →
      Tested language p i s u.heap (.normal answer,h) → Prepared (some (q,s)) h

theorem prepared (ok : prepare c = some h) : Prepared c h := by
  cases c with
  | none => cases ok;exact .none
  | some pair =>
    obtain ⟨q,s⟩ := pair
    rw [prepare] at ok
    obtain ⟨⟨p,i,u⟩,fresh,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨out,call,last⟩ := Assign.bind_some_iff.mp rest
    split at last
    next => cases last;exact .discard (RegExpSetSite.entered fresh) (RegExpSetSite.tested call)
    next => cases last

def build (c : Prior) (q : Input) : Option (Frame × World) := do
  let h ← prepare c
  create compile ⟨false,q⟩ h

def Built (c : Prior) (q : Input) (x : Frame) (t : World) :=
  ∃ h, Prepared c h ∧ Created compile ⟨false,q⟩ h x t

theorem built (ok : build c q = some (x,t)) : Built c q x t := by
  obtain ⟨h,first,second⟩ := Assign.bind_some_iff.mp ok
  exact ⟨h,prepared first,RegExpNameCreate.created second⟩

theorem independent (ok : Built c q x t) (found : (RegExpCursor.Method.exec.lookup x.id).Read t) :
    ∃ h, Prepared c h ∧ Created compile ⟨false,q⟩ h x t ∧
    ∀ out, Invoked x t none out ↔ RegExpNames.Executed (RegExpTemplate.native x)
      x.pattern t x.id missing out := by
  obtain ⟨h,first,second⟩ := ok
  refine ⟨h,first,second,fun out => ?_⟩
  rw [Invoked,and_iff_right found,and_iff_right (RegExpTemplate.original x).1,
    ← RegExpNames.exec_iff (RegExpTemplate.original x).1,omitted,RegExpNames.run_iff]

end JsProof.Test262.RegExpOutput

import Test262SuperKeyAction

/-!
The script result includes the conversion call, changed prototype,
assignment effects and independently read assertion. A successful result
therefore implies execution under the original super-reference machine.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperKey
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open CompoundAccess (constant)
open Objects.Compound.Property (Expression Hooks)
open SuperRef (Change Parent)
open JsProof.Test262.Runtime (Lexeme)

def Action.own (v : V) : Action → Option Descriptor
  | .add _ | .inc => some (.fresh v)
  | .get | .put _ => none

def Action.observe (v : V) (h : World) : Action → Option V
  | .put _ => ObjectBox.lookup h "result"
  | _ => some v

def Program.run (_strict : Bool) (p : Program) : Option World := do
  let s := p.make
  let h ← s.capture
  let (v,w) ← p.action.execute s h
  let obj ← w.node s.home
  guard (decide (obj.prototype = some s.second.id))
  guard (decide (obj.own (key "p") = p.action.own v))
  guard (decide (p.action.observe v w = some p.expected))
  return w

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true

def Passed (strict : Bool) (p : Program) (w : World) :=
  ∃ h v obj, p.make.Moved h ∧ ¬ Parent h p.make.home p.make.first.id ∧
    Trace p.make h p.action v w ∧ p.action.Ran strict p.make v w ∧
    w.node p.make.home = some obj ∧ obj.prototype = some p.make.second.id ∧
    obj.own (key "p") = p.action.own v ∧ p.action.observe v w = some p.expected

variable {strict : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  constructor
  · intro ok
    unfold Program.run at ok
    obtain ⟨t,moved,ok⟩ := unpack ok
    obtain ⟨⟨v,w⟩,ran,ok⟩ := unpack ok
    obtain ⟨obj,node,ok⟩ := unpack ok
    obtain ⟨_,proto,ok⟩ := unpack ok
    obtain ⟨_,own,ok⟩ := unpack ok
    obtain ⟨_,asserted,done⟩ := unpack ok
    cases done
    have ready := moved_iff.mp moved
    have step := executed_iff.mp ran
    exact ⟨t,v,obj,ready,ready.2.2.1.changed,step,traced strict ready step,node,
      of_decide_eq_true (guarded proto),of_decide_eq_true (guarded own),
      of_decide_eq_true (guarded asserted)⟩
  · rintro ⟨_,_,_,ready,_,step,_,node,proto,own,asserted⟩
    unfold Program.run
    refine repack (moved_iff.mpr ready) (repack (executed_iff.mpr step) (repack node ?_))
    rw [decide_eq_true proto,decide_eq_true own,decide_eq_true asserted];rfl

theorem Passed.redirected (ok : Passed strict p h) :
    ∃ t out, Prototypes.objectSet Proxies.inert p.make.heap (.object p.make.home)
      (.object p.make.second.id) = some (.normal out,t) ∧
      ¬ Parent t p.make.home p.make.first.id ∧
      Parent t p.make.home p.make.second.id ∧ Parent h p.make.home p.make.second.id := by
  obtain ⟨t,_,_,ready,changed,_,_,node,proto,_⟩ := ok
  obtain ⟨_,_,_,out,redirect,_⟩ := invoked ready.2.1.called
  exact ⟨t,out,redirect,changed,ready.2.2.1.after,_,node,proto⟩

theorem check_iff : p.check strict = true ↔ ∃ last, Passed strict p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run strict with
    | none => rw [hit] at ok; cases ok
    | some last => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

theorem Passed.unique {u : World} (a : Passed strict p h) (b : Passed strict p u) :
    h = u := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨ts,p,h,lexedWith lexAll bind comment lex strict,read,ok⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  rw [Program.both,Bool.and_eq_true] at checked
  cases mode with
  | false => exact pass bind comment lex read checked.1
  | true => exact pass bind comment lex read checked.2
end JsProof.Test262.SuperKey

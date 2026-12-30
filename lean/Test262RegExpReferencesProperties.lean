import Test262RegExpReferencesPair
import Test262RegExpTrackScope

/-! A destructuring property read uses the groups object as receiver
and initializes a distinct lexical binding only after a successful Get. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpReferences
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMeasured (evaluate Evaluated evaluated)
open PrimitiveHome (key)

open TopLevel (Env)
open StringScripts (getter)

def initializeNames (h : World) (g : ObjectId) : List String → Env → Option Env
  | [],e => some e
  | name::names,e => do
    let (v,_) ← StringMutation.read h g (key name)
    let next ← RegExpTrack.observe e v (some name)
    initializeNames h g names next

inductive Initialized (strict : Bool) (h : World) (g : ObjectId) :
    List String → Env → Env → Prop where
  | nil : Initialized strict h g [] e e
  | cons : Get getter h g (key name) (.object g) 3 (.normal v,h) →
      RegExpTrack.Observed strict e v (some name) next →
      Initialized strict h g names next t → Initialized strict h g (name::names) e t

theorem initialized (strict : Bool) (ok : initializeNames h g names e = some t) :
    Initialized strict h g names e t := by
  induction names generalizing e with
  | nil => cases ok;exact .nil
  | cons name names ih =>
    rw [initializeNames] at ok
    obtain ⟨⟨v,u⟩,read,more⟩ := Assign.bind_some_iff.mp ok
    have same := RegExpExecReuse.preserved read
    subst u
    obtain ⟨next,done,rest⟩ := Assign.bind_some_iff.mp more
    exact .cons (StringMutation.read_iff.mp read) (RegExpTrack.observed strict done) (ih rest)

def observeNames (e : Env) : Fields → Bool
  | [] => true
  | (name,s)::rest =>
    decide (e.read (.script false) (key name) = some (.primitive (.text s)) ∧
      e.read (.script true) (key name) = some (.primitive (.text s))) &&
      observeNames e rest

inductive Observed (strict : Bool) (e : Env) : Fields → Prop where
  | nil : Observed strict e []
  | cons : e.read (.script strict) (key name) = some (.primitive (.text s)) →
      Observed strict e fs → Observed strict e ((name,s)::fs)

theorem observed (strict : Bool) (ok : observeNames e fields = true) :
    Observed strict e fields := by
  induction fields with
  | nil => exact .nil
  | cons a fs ih =>
    obtain ⟨name,s⟩ := a
    obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp ok
    refine .cons ?_ (ih rest)
    have both := of_decide_eq_true yes
    cases strict
    · exact both.1
    · exact both.2

end JsProof.Test262.RegExpReferences

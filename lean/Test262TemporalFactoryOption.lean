import Test262TemporalFactoryOptionRead
import Test262TemporalFactoryOptionBlock

/-!
Each accepted Script has an execution for every compatible initial
realm and also one closed example. This avoids vacuous contracts.
The source, including the directive for strict mode, remains attached.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalOverflow (Item Held Made Backed factoryOK)
open TemporalTypes (Global TypeErrorInfo)
open TemporalStringOption (Expected Clear V)
open Values (Text Number)

variable {S : Type} {w t u z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {q : Trial} {x : Item} {s : Sample} {y : V} {v : Payload} {strict : Bool}
variable {p : Program}

def Verified (strict : Bool) (p : Program) :=
  ValidProgram p ∧ ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (w : World S),
    Context r e p.family w → ∃ t, Executed strict r e p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p :=
  ⟨valid ok,fun _ _ _ _ ctx => execute strict ctx (valid ok)⟩

open TemporalInvalid.Example in
theorem realized (h : Verified strict p) :
    ∃ r e, ∃ w t : World Unit, Context r e p.family w ∧ Executed strict r e p w t := by
  let s := site p.family
  obtain ⟨_,node,_,pres⟩ := World.push_state (world s) (box "constructor" 9) none
  let start := (world s).push (box "constructor" 9) none
  obtain ⟨_,_,_,later⟩ := World.push_state start {} none
  have g : Global realm ⟨8,9⟩ s (start.push {} none) :=
    ⟨(live s).preserved (World.append pres later),
      ⟨_,(later.2 _ _ node).1,Object.own_put _ _ _⟩,by decide⟩
  have clear : Clear realm (world s) :=
    ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{},rfl,rfl,fun _ => rfl⟩⟩
  have ctx : Context realm ⟨8,9⟩ p.family (start.push {} none) :=
    ⟨g,clear.preserved (World.append pres later)⟩
  obtain ⟨t,witness⟩ := h.2 Unit _ _ _ ctx
  exact ⟨_,_,_,t,ctx,witness⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalFactoryOption

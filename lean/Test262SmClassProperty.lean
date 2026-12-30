import Test262SmClassPropertyBind

/-!
The parsed program fixes which operation sequence is required for a passing script. Runtime agreement includes the actual values left on the receiver objects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassProperty
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)

open SmClassPrototype (same endCheck verify verify_iff)

def approved : Program → Bool
  | .property x => (bind x).isSome
  | .method x => (run x).isSome

def Runs : Program → Prop
  | .property x => ∃ t, Bound x t
  | .method x => ∃ t, Round x t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  cases p with
  | property x =>
    constructor
    · intro ok
      cases r : bind x with
      | none => change (bind x).isSome = true at ok; rw [r] at ok; cases ok
      | some t => exact ⟨t,bind_iff.mp r⟩
    · rintro ⟨_,hit⟩
      change (bind x).isSome = true
      rw [bind_iff.mpr hit]
      rfl
  | method x =>
    constructor
    · intro ok
      cases r : run x with
      | none => change (run x).isSome = true at ok; rw [r] at ok; cases ok
      | some t => exact ⟨t,round_iff.mp r⟩
    · rintro ⟨_,hit⟩
      change (run x).isSome = true
      rw [round_iff.mpr hit]
      rfl

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmClassProperty

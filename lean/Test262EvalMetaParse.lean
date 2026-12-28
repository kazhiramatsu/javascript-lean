import Test262EvalMetaCatch
import Test262EvalMetaNormal

/-!
Complete successful wrappers and two-way checker. The positive controls rely on parameterized runtime proofs for both call kinds and both prototype reads. Rejected controls must supply the actual syntax rule and the preserved state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalMeta
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)

namespace Read

def target : Reader Program := fun ts => do
  let t ← take [.word "var",.word "newTarget",.eq,.word "null",.semi,
    .word "var",.word "getNewTarget",.eq,.word "function",.lp,.rp,.lc,
    .word "newTarget",.eq] ts
  let (s,t) ← invoke true t
  let tail ← take [.rc,.semi,.word "getNewTarget",.lp,.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "newTarget",.comma,.word "undefined",
    .rp,.semi,.word "new",.word "getNewTarget",.lp,.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "newTarget",.comma,
    .word "getNewTarget",.rp,.semi] t
  pure (.construct s,tail)

def member :=
  take [.word "o",.dot,.word "method",.lp,.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "superProp",.comma]

def prototype : Reader Program := fun ts => do
  let t ← take [.word "var",.word "superProp",.eq,.word "null",.semi,
    .word "var",.word "o",.eq,.lc,.word "test262",.colon,.word "null",.comma,
    .word "method",.lp,.rp,.lc,.word "superProp",.eq] ts
  let (s,t) ← invoke true t
  let t ← member (← take [.rc,.rc,.semi] t)
  let (n,t) ← numberToken (← take [.word "undefined",.rp,.semi,.word "Object",.dot,
    .word "setPrototypeOf",.lp,.word "o",.comma,.lc,.word "test262",.colon] t)
  let (v,t) ← numberToken (← member (← take [.rc,.rp,.semi] t))
  pure (.prototype s n v,← take [.rp,.semi] t)

def script : Reader Program := fun ts =>
  caught ts <|> executed ts <|> evaluatedArg ts <|> evaluated ts <|> target ts <|> prototype ts

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,source,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact source
    | cons => cases ok
  · exact fun ok => repack ok rfl

def check : Program → Bool
  | .rejects p => (blocked p initial).isSome
  | .twice a b =>
    match blocked a initial with
    | some h => (blocked b (reset h)).isSome
    | none => false
  | .construct s => decide (inner s = some .target)
  | .prototype s n expected =>
    decide (inner s = some (.property (ascii "test262"))) && decide (n = expected)

def Effects (caller : Bool) : Program → Prop
  | .rejects p => ∃ h, Blocked p initial h ∧ Runs p.kind.env caller p.call initial .syntaxError initial
  | .twice p q => ∃ h t, Blocked p initial h ∧ Blocked q (reset h) t ∧
      Runs p.kind.env caller p.call initial .syntaxError initial ∧
      Runs q.kind.env caller q.call (reset h) .syntaxError (reset h) ∧
      (initial.allocate fault).1 ≠ ((reset h).allocate fault).1
  | .construct s => inner s = some .target ∧
      ordinaryCall caller s .undef initial = some (.normal .undef,afterCall) ∧
      construct caller s afterCall = some (.normal (.object allocated.1),
        save allocated.2 (.object targetId)) ∧
      afterCall.extra.assigned = .undef ∧ allocated.1 ≠ targetId ∧
      afterCall.node allocated.1 = none ∧ allocated.2.node allocated.1 = some {prototype := some 5}
  | .prototype s n expected => inner s = some (.property (ascii "test262")) ∧ n = expected ∧
      methodCall caller s initial = some afterCall ∧
      Objects.Prototypes.Modified (another n).2 homeId (some (another n).1)
        (.normal true,retarget n) ∧
      methodCall caller s (retarget n) = some (save (retarget n) (num expected)) ∧
      home.own (key "test262") = some (.fresh (.primitive .null))

theorem check_iff (caller : Bool) (p : Program) : check p = true ↔ Effects caller p := by
  cases p with
  | rejects p =>
    constructor
    · intro ok
      cases h : blocked p initial with
      | none => rw [check,h] at ok; cases ok
      | some t =>
        have w := blocked_iff.mp h
        exact ⟨t,w,(w.early caller).2.1⟩
    · rintro ⟨_,w,_⟩
      rw [check,blocked_iff.mpr w]
      rfl
  | twice p q =>
    constructor
    · intro ok
      rw [check] at ok
      cases first : blocked p initial with
      | none => rw [first] at ok; cases ok
      | some h =>
        rw [first] at ok
        change (blocked q (reset h)).isSome = true at ok
        cases second : blocked q (reset h) with
        | none => rw [second] at ok; cases ok
        | some t =>
          have a := blocked_iff.mp first
          have b := blocked_iff.mp second
          exact ⟨h,t,a,b,(a.early caller).2.1,(b.early caller).2.1,two_errors a b⟩
    · rintro ⟨h,t,a,b,_⟩
      rw [check,blocked_iff.mpr a]
      change (blocked q (reset h)).isSome = true
      rw [blocked_iff.mpr b]
      rfl
  | construct text =>
    rw [check,decide_eq_true_eq]
    exact ⟨fun parse => ⟨parse,target_pair parse caller⟩,fun ok => ok.1⟩
  | prototype text n expected =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨fun ⟨parse,eq⟩ => by
      subst expected
      exact ⟨parse,rfl,super_pair parse caller n⟩,fun ok => ⟨ok.1,ok.2.1⟩⟩

end JsProof.Test262.EvalMeta

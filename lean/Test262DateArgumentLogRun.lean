import Test262DateArgumentState
import ObjectArguments
import Test262DateExpr

/-!
The only free effects of the converting function are three local writes.
The event projection executes them in the order given in the Script.
It then exposes the common indexed and length descriptors of arguments
in both modes. Neither aliasing nor callee is inspected.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateArgumentLog
open Objects Objects.Dates
open DateArgument
open DateJSONCall (Event)
open Values (Number Text)
open GeneratorMeta (V)
open DateJSONRealm (realm)

structure Program where
  first : Bool
  count : Nat
  length : Nat
  hint : Text
  deriving Lean.ToExpr

structure Local where
  count : Int := 0
  self : V := .undef
  args : List V := []

def plusOne (n : Int) : DateExpr.Expr := ⟨.literal n,[(.add,.literal 1)]⟩

def increment (l : Local) : Option Local := do
  let count ← DateExpr.Expr.eval [] (plusOne l.count)
  return {l with count}

def record (l : Local) (e : Event) : Local := {l with self := e.receiver, args := e.args}

def writes (first : Bool) (l : Local) (e : Event) : Option Local := do
  if first then return record (← increment l) e
  else increment (record l e)

def result := invoked initial .undef

def observed (p : Program) : Option Local := do
  let [e] := result.heap.extra.events | none
  writes p.first {} e

def check (p : Program) :=
  (observed p).any fun l =>
    (Number.ofInt l.count).sameValue (.ofNat p.count) && decide (l.self = target) &&
      decide ((Arguments.visible 7 l.args).own Assign.lengthKey = some (Arguments.size p.length)) &&
      decide ((Arguments.visible 7 l.args).own (Assign.indexKey 0) =
        some (.fresh (.primitive (.text p.hint))))

structure Seen (p : Program) (l : Local) : Prop where
  count : (Number.ofInt l.count).sameValue (.ofNat p.count) = true
  receiver : l.self = target
  length : (Arguments.visible 7 l.args).own Assign.lengthKey = some (Arguments.size p.length)
  hint : (Arguments.visible 7 l.args).own (Assign.indexKey 0) =
    some (.fresh (.primitive (.text p.hint)))

def call : Event := ⟨23,target,[Conversion.Exotic.argument none]⟩

theorem actual (p : Program) :
    observed p = some ⟨1,target,[Conversion.Exotic.argument none]⟩ := by
  cases p with | mk first => cases first <;> rfl

structure Verified (p : Program) : Prop where
  setup : Installed
  returned : Execute (DateArgument.bind initial .undef) (.normal .invalid,result.heap)
  once : result.heap.extra.events = [call]
  counted : DateExpr.Evaluated [] (plusOne 0) 1
  placed : ∃ i t, DateRealm.Created realm result .invalid i t ∧
    t.heap.extra.events = [call] ∧ ∃ l, writes p.first {} call = some l ∧
      l.self = call.receiver ∧ l.args = call.args ∧ Seen p l

theorem verified {p} (ok : check p = true) : Verified p := by
  have next := ready.after .undef
  obtain ⟨i,t,made⟩ := DateRealm.create next.date (e := .invalid) trivial
  have stable : t.heap.extra.events = [call] :=
    congrArg DateJSONCall.State.events made.extendsOld.1
  rw [check,actual] at ok
  let l : Local := ⟨1,target,[Conversion.Exotic.argument none]⟩
  change ((Number.ofInt l.count).sameValue (.ofNat p.count) && decide (l.self = target) &&
      decide ((Arguments.visible 7 l.args).own Assign.lengthKey = some (Arguments.size p.length)) &&
      decide ((Arguments.visible 7 l.args).own (Assign.indexKey 0) =
        some (.fresh (.primitive (.text p.hint))))) = true at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,decide_eq_true_eq] at ok
  exact ⟨installed,ready.returned Argument.undefined_argument,rfl,DateExpr.evaluated rfl,
    i,t,made,stable,l,actual p,rfl,rfl,ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

end JsProof.Test262.DateArgumentLog

import Test262BigIntWidthRun

/-! Closed slots on number-hint coercion objects. Reuse the DataView
literal grammar for inert, ordinary, throwing and object-returning
members. A separately stored handler supplies the primitive body or
the tracked counter mutation at the same fresh function identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.BigIntWidth.Parser
open Objects
open TypedArrayBrands (Reader Tokens)
open DataViewBytes (HookName)
open DataViewPrimitive (Field)
open BigIntConversion.Parser (literal)

structure Scope where
  poison : Option String := none
  custom : Option String := none
  counter : Option String := none
  objects : List (String × Callbacks) := []

def Scope.fresh (env : Scope) (name : String) :=
  Realm.scriptIdentifier name && env.poison != some name && env.custom != some name &&
    env.counter != some name && !(env.objects.any (fun p => p.1 == name))

def primitiveValue : Reader Objects.Value
  | .word "Symbol" :: .lp :: .rp :: rest
  | .word "Symbol" :: .lp :: .text _ :: .rp :: rest => some (.symbol 4,rest)
  | ts => do
    let (d,rest) ← literal ts
    return (.primitive d,rest)

def slot : HookName → Nat
  | .toPrimitive => 2
  | .valueOf => 3
  | .toString => 4

def counter (env : Scope) : Reader Handler
  | .lp :: .rp :: .lc :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word actual :: .comma :: .decimal n :: .rp :: .semi :: .word increment ::
    .question :: .semi :: .word "return" :: xs => do
    guard (env.counter = some actual ∧ actual = increment ∧ n < 2^53)
    let (v,.semi :: .rc :: rest) ← primitiveValue xs | none
    return (.counted n v,rest)
  | _ => none

def handler : Reader Handler
  | .colon :: .word "function" :: .lp :: .rp :: .lc :: .word "return" :: xs => do
    let (v,.semi :: .rc :: rest) ← primitiveValue xs | none
    return (.constant v,rest)
  | _ => none

def update (env : Scope) (p : Callbacks) (k : HookName) (ts : Tokens) :
    Option (Callbacks × Tokens) := do
  if let some (h,rest) := (handler ts <|> counter env ts) then
    -- The heap stores only the slot identity. The handler associated
    -- with that identity in bodies dispatches before the default body.
    let shape ← DataViewPrimitive.Parser.assign p.shape k (.method .self)
    return (⟨shape,(slot k,h) :: p.bodies⟩,rest)
  let .colon :: xs := ts | none
  -- Neither unbound declaration can match a source identifier.
  let scope : DataViewPrimitive.Scope := ⟨"","",env.poison.getD "",env.custom.getD ""⟩
  let (field,rest) ← DataViewPrimitive.Parser.field scope xs
  let shape ← DataViewPrimitive.Parser.assign p.shape k field
  return ({p with shape},rest)

def fields (env : Scope) : Nat → Callbacks → Reader Callbacks
  | _,p,.rc :: rest => some (p,rest)
  | 0,_,_ => none
  | n+1,p,xs => do
    let (k,xs) ← DataViewBytes.Parser.hook xs
    let (next,tail) ← update env p k xs
    match tail with
    | .rc :: rest => return (next,rest)
    | .comma :: rest => fields env n next rest
    | _ => none

def argument (env : Scope) : Reader Input
  | .lb :: .rb :: xs => some (.array none,xs)
  | .lb :: xs => do
    let (v,.rb :: tail) ← literal xs | none
    return (.array (some v),tail)
  | .lc :: xs => do
    let (p,tail) ← fields env 3 {} xs
    return (.object p,tail)
  | .word "Object" :: .lp :: xs => do
    let (v,.rp :: tail) ← primitiveValue xs | none
    return (.box v,tail)
  | xs => do
    if let .word name :: rest := xs then
      if let some (_,p) := env.objects.find? (fun pair => pair.1 == name) then
        return (.object p,rest)
    let (v,tail) ← primitiveValue xs
    return (.direct v,tail)

end JsProof.Test262.BigIntWidth.Parser

import Test262SpeciesProbeNative

/-! The same intrinsic may be named by its global binding or its
Number member. Local names cannot shadow a global or the extra harness
binding, even when a var declaration follows the initial assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.SpeciesProbes
open Objects

abbrev Reader := SpeciesScripts.Reader
abbrev Tokens := SpeciesScripts.Tokens
abbrev Scalar := SpeciesScripts.Scalar
abbrev lexAll := AccessorScan.lexAll

structure Counter where
  name : String
  start : Nat
  callback : String
  amount : Nat
  deriving Lean.ToExpr, Repr

inductive Action where
  | map (counter : Counter) (expected : Nat)
  | filter (counter : Counter) (expected : Nat)
  | edit (method : SpeciesEdits.Method)
  deriving Lean.ToExpr, Repr

structure Program where
  queried : Reference
  answer : Bool
  source : String
  items : List Scalar
  assigned : Reference
  fault : SpeciesScripts.Fault
  action : Action
  deriving Lean.ToExpr, Repr

def localId (name : String) : Bool :=
  SpeciesScripts.Parser.name name && name != "isConstructor"

theorem reserved {name : String} (ok : localId name = true) :
    JsProof.Test262.Realm.scriptNames.contains name = false ∧ name ≠ "isConstructor" := by
  obtain ⟨protectedName,other⟩ := (Bool.and_eq_true _ _).mp ok
  refine ⟨SpeciesScripts.Parser.not_reserved protectedName,?_⟩
  intro same
  cases same
  cases other

private def small : Scalar → Bool
  | .constant (.whole false n) => decide (n ≤ ArraySearch.limit)
  | _ => false

def valid (p : Program) : Bool :=
  localId p.source && p.items.all small && decide (p.queried.native = p.assigned.native) &&
    match p.action with
    | .edit _ => true
    | .map c e | .filter c e =>
      localId c.name && localId c.callback && c.name != p.source && c.callback != p.source &&
        c.name != c.callback && decide (c.start ≤ ArraySearch.limit) &&
        decide (c.amount ≤ 1) && decide (e ≤ ArraySearch.limit)

namespace Parser

def native : String → Option Native
  | "parseInt" => some .integer
  | "parseFloat" => some .decimal
  | _ => none

def reference : Reader Reference
  | .word "Number" :: .dot :: .word fn :: tail => do return (⟨← native fn,true⟩,tail)
  | .word fn :: tail => do return (⟨← native fn,false⟩,tail)
  | _ => none

def precondition : Reader (Reference × Bool)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word "isConstructor" :: .lp :: xs => do
    let (ref,.rp :: .comma :: .word flag :: rest) ← reference xs | none
    guard (flag == "true" || flag == "false")
    return ((ref,flag == "true"),← AccessorScripts.Parser.endAssertion rest)
  | _ => none

def callback : Reader (Option Counter)
  | .word "var" :: .word name :: .gt :: .decimal start :: .semi :: xs => do
    let (.assign true cb (.routine 0 (.add id amount)),rest) ← SpeciesScripts.Parser.statement xs | none
    guard (name == id)
    return (some ⟨name,start,cb,amount⟩,rest)
  | xs => some (none,xs)

def assignment (id : String) : Reader Reference := fun xs => do
  let (.write (.name owner) key (.record none),rest) ← SpeciesScripts.Parser.statement xs | none
  guard (owner == id && key == ArraySpecies.ctorKey)
  let .word target :: .dot :: .word "constructor" :: .lb :: .word "Symbol" :: .dot ::
      .word "species" :: .rb :: .gt :: more := rest | none
  guard (target == id)
  let (fn,.semi :: tail) ← reference more | none
  return (fn,tail)

def assertions (id : String) (counter : Option Counter)
    (xs : Tokens) : Option (SpeciesScripts.Fault × Action) := do
  match counter with
  | none =>
    let (.throws fault ⟨m,.name target,false,[]⟩,[]) ← SpeciesEdits.Parser.statement xs | none
    guard (target == id)
    return (fault,.edit m)
  | some c =>
    let (.throws fault ⟨m,.name target,false,some (.named cb)⟩,rest) ←
      SpeciesScripts.Parser.statement xs | none
    guard (target == id && cb == c.callback)
    let (.assertValue (.same name (.constant (.whole false expected))),[]) ←
      SpeciesScripts.Parser.statement rest | none
    guard (name == c.name)
    match m with
    | .map => return (fault,.map c expected)
    | .filter => return (fault,.filter c expected)
    | _ => none

def program (xs : Tokens) : Option Program := do
  let ((ref,answer),rest) ← precondition xs
  let (.assign true id (.array items false),rest) ← SpeciesScripts.Parser.statement rest | none
  let (counter,rest) ← callback rest
  let (fn,rest) ← assignment id rest
  let (fault,action) ← assertions id counter rest
  return ⟨ref,answer,id,items,fn,fault,action⟩

end Parser

-- The shared scalar parser can also fold arithmetic and Number constants.
-- This fragment requires literal array elements and expected counter values.
private def literal (tok : Lex.Token) : Bool :=
  match tok.kind with
  | .word "Math" | .word "MAX_SAFE_INTEGER" | .sign _ => false
  | _ => true

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all literal)
  let p ← Parser.program (ts.map Lex.Token.kind)
  guard (valid p)
  return p

theorem parsed {ts : Lex.Tokens} {p : Program} (ok : parse ts = some p) :
    valid p = true := by
  obtain ⟨_,_,body⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨q,_,rest⟩ := Assign.bind_some_iff.mp body
  cases closed : valid q with
  | false => rw [closed] at rest;cases rest
  | true => rw [closed] at rest;cases rest;exact closed

theorem same_native {p : Program} (ok : valid p = true) :
    p.queried.native = p.assigned.native := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact of_decide_eq_true ok.1.2

end JsProof.Test262.SpeciesProbes

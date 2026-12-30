import Test262TemporalParametersData
import Test262GlobalNames

/-!
Support exactly one optional source binding. Scalar references
and array spreads use different syntax. Split fields from the
description and optional reference year only after accounting for
the expanded argument count.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParameters
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)
open TemporalLex (Reader take word string family endTest)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

namespace Parser

def idOK (name : String) :=
  JsProof.Test262.Realm.scriptIdentifier name &&
  !["Temporal","TemporalHelpers","undefined","NaN","Infinity","arguments","eval","assert"].contains name

def binding (ts : Tokens) : Option (String × Tokens) := do
  let (name,t) ← word (← take [.word "const"] ts)
  guard (idOK name)
  return (name,← take [.eq] t)

def atom : Reader Atom
  | ⟨.js .minus,_⟩::⟨.js (.number 0),_⟩::t => some (.negZero,t)
  | ts => do
    let (x,t) ← TemporalConstruct.literal ts
    return (.normal x,t)

def literals (close : Runtime.Lexeme) : Nat → Reader (List Atom)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [close] ts then return ([],t)
    let (x,t) ← atom ts
    if let some t := take [close] t then return ([x],t)
    let (xs,t) ← literals close n (← take [.comma] t)
    return (x::xs,t)

def seed : Reader Seed := fun ts => do
  if let some (id,t) := binding ts then
    if let some u := take [.lb] t then
      let (xs,v) ← literals .rb 12 u
      return (.array id xs,← take [.semi] v)
    if let some (x,v) := atom t then
      return (.scalar id x,← take [.semi] v)
  return (.empty,ts)

def use (s : Seed) (ts : Tokens) : Option Tokens :=
  match s with
  | .empty => none
  | .scalar name _ => take [.word name] ts
  | .array name _ => take [.word "#spread",.word name] ts

def terms (s : Seed) (ts : Tokens) : Option (Terms × Tokens) := do
  if let some t := use s ts then
    if let some u := take [.rp] t then return (⟨true,[]⟩,u)
    let (xs,t) ← literals .rp 14 (← take [.comma] t)
    return (⟨true,xs⟩,t)
  let (xs,t) ← literals .rp 14 ts
  return (⟨false,xs⟩,t)

def suffix (h : Helper) : List Atom → Option (Option Int)
  | [] | [.normal (.text _)] => some none
  | [.normal (.text _),.normal (.integer y)] =>
    -- The pinned helper uses split("-")[0] to recover the reference year.
    if h = .monthDay ∧ 0 ≤ y then some (some y) else none
  | _ => none

def fields (h : Helper) (s : Seed) (ts : Tokens) : Option ((Terms × Option Int) × Tokens) := do
  let (xs,t) ← terms s (← take [.comma] ts)
  let used := if xs.useSeed then s.items.length else 0
  guard (used ≤ h.arity ∧ h.arity ≤ used + xs.rest.length)
  let n := h.arity - used
  let ref ← suffix h (xs.rest.drop n)
  return ((⟨xs.useSeed,xs.rest.take n⟩,ref),← take [.semi] t)

def helperOf (name : String) :=
  ([.date,.dateTime,.yearMonth,.monthDay,.duration,.time] : List Helper).find? (fun h => h.name == name)

def helper (ts : Tokens) : Option (Helper × Tokens) := do
  let (id,t) ← word (← take [.word "TemporalHelpers",.dot] ts)
  return (← helperOf id,← take [.lp] t)

def create (s : Seed) (ts : Tokens) : Option ((Family × Terms) × Tokens) := do
  let (f,t) ← family (← take [.word "new"] ts)
  let (args,t) ← terms s (← take [.lp] t)
  return ((f,args),t)

end Parser

end JsProof.Test262.TemporalParameters

import ObjectToDescriptor

/-!
ECMA-262 (2025) §15.5 YieldExpression and §§7.4, 27.5.
A query is one observable property read or function invocation.
A synchronous delegation forwards a non-final result as the very
object received, without reading its value or synthesizing a done flag.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldDelegate
open Values Objects

abbrev V := Objects.Value

inductive Field where
  | iterator | next | leave | raise | done | value
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Method where
  | next | leave | raise
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.field : Method → Field
  | .next => .next
  | .leave => .leave
  | .raise => .raise

structure Request where
  method : Method
  value : V
  deriving Repr

structure Record where
  iterator : ObjectId
  captured : V
  deriving Repr

inductive Site where
  | iterator
  | method (which : Method)
  | close
  | missingThrow
  deriving Repr, DecidableEq

inductive Fault where
  | typeError (whereAt : Site)
  | referenceError
  | user (value : V)
  deriving Repr

abbrev Response := Except Fault V

inductive Query where
  | get (target : ObjectId) (field : Field)
  | call (site : Site) (receiver : ObjectId) (callee : V) (args : List V)
  deriving Repr

inductive Phase where
  | method (source : ObjectId)
  | acquire (source : ObjectId) (fn : V)
  | capture (iterator : ObjectId)
  | select (record : Record) (request : Request)
  | invoke (record : Record) (request : Request) (fn : V)
  | complete (record : Record) (which : Method) (answer : ObjectId)
  | value (which : Method) (answer : ObjectId)
  | closing (iterator : ObjectId)
  | cleanup (iterator : ObjectId) (fn : V)
  deriving Repr

inductive Exit where
  | yield (record : Record) (answer : ObjectId)
  | normal (value : V)
  | returned (value : V)
  | abrupt (problem : Fault)
  deriving Repr

inductive Move where
  | continueAt (p : Phase)
  | stop (r : Exit)
  deriving Repr

def resume (r : Record) (q : Request) : Phase :=
  match q.method with
  | .next => .invoke r q r.captured
  | .leave | .raise => .select r q

def Phase.query : Phase → Query
  | .method src => .get src .iterator
  | .acquire src f => .call .iterator src f []
  | .capture i => .get i .next
  | .select r q => .get r.iterator q.method.field
  | .invoke r q f => .call (.method q.method) r.iterator f [q.value]
  | .complete _ _ j => .get j .done
  | .value _ j => .get j .value
  | .closing i => .get i .leave
  | .cleanup i f => .call .close i f []

def nullish : V → Bool
  | .primitive .null | .primitive .undef => true
  | _ => false

def violation (site : Site) : Move := .stop (.abrupt (.typeError site))

def Phase.advance : Phase → V → Move
  | .method src,fn =>
    if nullish fn then violation .iterator else .continueAt (.acquire src fn)
  | .acquire _ _,.object i => .continueAt (.capture i)
  | .acquire ..,_ => violation .iterator
  | .capture i,fn =>
    .continueAt (.invoke ⟨i,fn⟩ ⟨.next,.undef⟩ fn)
  | .select r q,fn =>
    if nullish fn then
      match q.method with
      | .leave => .stop (.returned q.value)
      | .raise => .continueAt (.closing r.iterator)
      | .next => violation (.method .next)
    else .continueAt (.invoke r q fn)
  | .invoke r q _,.object j => .continueAt (.complete r q.method j)
  | .invoke _ q _,_ => violation (.method q.method)
  | .complete r k j,v =>
    if Objects.Properties.truthy v then .continueAt (.value k j) else .stop (.yield r j)
  | .value .leave _,v => .stop (.returned v)
  | .value _ _,v => .stop (.normal v)
  | .closing i,fn =>
    if nullish fn then violation .missingThrow else .continueAt (.cleanup i fn)
  | .cleanup ..,.object _ => violation .missingThrow
  | .cleanup ..,_ => violation .close

def Phase.react (p : Phase) : Response → Move
  | .error e => .stop (.abrupt e)
  | .ok v => p.advance v

def Phase.height : Phase → Nat
  | .method _ => 6
  | .acquire .. => 5
  | .capture .. | .select .. => 4
  | .invoke .. => 3
  | .complete .. | .closing .. => 2
  | .value .. | .cleanup .. => 1

abbrev Host (S : Type) := S → Query → Option (Response × S)

structure Event where
  query : Query
  answer : Response
  deriving Repr

structure Receipt (S : Type) where
  outcome : Exit
  state : S
  events : List Event
  deriving Repr

def Receipt.before (event : Event) (r : Receipt S) : Receipt S :=
  {r with events := event :: r.events}

def drive (host : Host S) : Nat → S → Phase → Option (Receipt S)
  | 0,_,_ => none
  | fuel+1,h,p => do
    let (reply,a) ← host h p.query
    let ev := Event.mk p.query reply
    match p.react reply with
    | .stop exit => return ⟨exit,a,[ev]⟩
    | .continueAt next =>
      let endState ← drive host fuel a next
      return endState.before ev

def transact (host : Host S) (h : S) (p : Phase) := drive host p.height h p
end JsProof.Test262.YieldDelegate

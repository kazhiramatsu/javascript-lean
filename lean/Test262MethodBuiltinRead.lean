import Test262TemporalBuiltin
import Test262Methods
import ObjectGlobalBindingRules

/-!
Unmodified built-in functions under ECMA-262 §18. Distinguish the
2025 method table from additions in the 2026 edition. The target is
selected by the reference in the first query. All further operands
must repeat that reference, including the optional Script var alias.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.MethodBuiltin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii)
open TemporalBuiltin (Target Paths Parents ValueSlot PrototypeSlot)
open IntrinsicOwn (HasSlot slot Reads Published)
open ProtoRealm.Read (word take Reader)
open ProxyCall.Read (assertionEnd)
open IntrinsicVerify.Read (assertion bit)
open TemporalBuiltin.Read (string parent)

abbrev Tokens := IntrinsicVerify.Tokens
def lexAll := IntrinsicVerify.lexAll

inductive Site where
  | toJSON | parse | stringify | rawJSON | isRawJSON | fromAsync
  deriving Repr, Lean.ToExpr, DecidableEq

def Site.modern : Site → Bool
  | .rawJSON | .isRawJSON | .fromAsync => true
  | _ => false

def Site.owner : Site → String
  | .toJSON => "Date"
  | .fromAsync => "Array"
  | _ => "JSON"

def Site.proto : Site → Bool
  | .toJSON => true
  | _ => false

def Site.name : Site → String
  | .toJSON => "toJSON"
  | .parse => "parse"
  | .stringify => "stringify"
  | .rawJSON => "rawJSON"
  | .isRawJSON => "isRawJSON"
  | .fromAsync => "fromAsync"

def Site.arity : Site → Nat
  | .parse => 2
  | .stringify => 3
  | _ => 1

def Site.target (s : Site) : Target := .method s.owner s.proto s.name

def Site.ownerPath (s : Site) : List String :=
  if s.proto then [s.owner,"prototype"] else [s.owner]

def Site.parts (s : Site) : List Runtime.Lexeme :=
  [.word s.owner,.dot] ++ (if s.proto then [.word "prototype",.dot] else []) ++ [.word s.name]

-- 2026 §§23.1.2.2, 25.5.1 and 25.5.3. They do not extend the 2025 table.
def additional : Properties.Table :=
  [⟨["Array"],"fromAsync","fromAsync",1⟩, ⟨["JSON"],"isRawJSON","isRawJSON",1⟩,
   ⟨["JSON"],"rawJSON","rawJSON",1⟩]

def Site.table (s : Site) : Properties.Table :=
  if s.modern then additional else Properties.standard s.owner

theorem registered (s : Site) :
    TemporalBuiltin.attached s.table s.ownerPath s.name = true := by
  cases s <;> rfl

theorem method (s : Site) :
    ∃ m ∈ s.table, m.owner = s.ownerPath ∧ m.key = s.name :=
  TemporalBuiltin.selected (registered s)

inductive Last where
  | descriptor
  | own (b : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  site : Site
  alias : Bool
  kind : Option Text
  tag : Option Text
  functionParent : Bool
  last : Last
  deriving Repr, Lean.ToExpr

namespace Read

def json : Reader Site
  | ⟨.word "parse",_⟩::t => some (.parse,t)
  | ⟨.word "stringify",_⟩::t => some (.stringify,t)
  | ⟨.word "rawJSON",_⟩::t => some (.rawJSON,t)
  | ⟨.word "isRawJSON",_⟩::t => some (.isRawJSON,t)
  | _ => none

def target (alias : Bool) : Reader Site := fun t => do
  if alias then return (.parse,← take [.word "parse"] t)
  if let some t := take Site.fromAsync.parts t then return (.fromAsync,t)
  if let some t := take Site.toJSON.parts t then return (.toJSON,t)
  json (← take [.word "JSON",.dot] t)

def optional (lhs : List Runtime.Lexeme) : Reader (Option Text) := fun t => do
  let some u := take (assertion ++ lhs ++ [.comma]) t | return (none,t)
  let (s,u) ← string u
  return (some s,← assertionEnd u)

def last (xs : List Runtime.Lexeme) (t : Tokens) : Option Last := do
  let t ← take assertion t
  let proto := Runtime.Lexeme.str (ascii "prototype")
  if let some u := take ([.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] ++ xs ++
      [.comma,proto,.rp,.comma,.word "undefined"]) t then
    let [] ← assertionEnd u | none
    return .descriptor
  let (b,u) ← bit (← take (xs ++ [.dot,.word "hasOwnProperty",.lp,proto,.rp,.comma]) t)
  let [] ← assertionEnd u | none
  return .own b
end Read

def parse (ts : Tokens) : Option Program := do
  let init := take ([.word "var",.word "parse",.eq] ++ Site.parse.parts ++ [.semi]) ts
  let t ← take [.word "assert",.lp,.word "Object",.dot,.word "isExtensible",.lp]
    (init.getD ts)
  let (s,t) ← Read.target init.isSome t
  let t ← assertionEnd (← take [.rp] t)
  let xs := if init.isSome then [Runtime.Lexeme.word "parse"] else s.parts
  let (kind,t) ← Read.optional (.word "typeof"::xs) t
  let (tag,t) ← Read.optional ([.word "Object",.dot,.word "prototype",.dot,.word "toString",
    .dot,.word "call",.lp] ++ xs ++ [.rp]) t
  let t ← take (assertion ++ [.word "Object",.dot,.word "getPrototypeOf",.lp] ++ xs ++
    [.rp,.comma]) t
  let (b,t) ← parent t
  let t ← assertionEnd (← take [.dot,.word "prototype"] t)
  return ⟨s,init.isSome,kind,tag,b,← Read.last xs t⟩
end JsProof.Test262.MethodBuiltin
